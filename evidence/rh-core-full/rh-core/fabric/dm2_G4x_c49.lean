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
namespace RB2_G4x_c49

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

theorem rp1 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (39/64) 78 128 (10997137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1382107/2097152) :=
  rpow_hi 2 (by norm_num) (77/128) 77 128 (1382107/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4412282579/5000000000) ≤ Real.cos (5431/2048) ∧ Real.cos (5431/2048) ≤ (-8824565157/10000000000)) ∧ ((2351969907/5000000000) ≤ Real.sin (5431/2048) ∧ Real.sin (5431/2048) ≤ (940787963/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (39/64) 78 128 (8589621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (8663667/16777216) :=
  rpow_hi 3 (by norm_num) (77/128) 77 128 (8663667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9379922561/10000000000) ≤ Real.cos (725/2048) ∧ Real.cos (725/2048) ≤ (4689961281/5000000000)) ∧ ((3466562091/10000000000) ≤ Real.sin (725/2048) ∧ Real.sin (725/2048) ≤ (866640523/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (39/64) 78 128 (7208409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (7286909/16777216) :=
  rpow_hi 4 (by norm_num) (77/128) 77 128 (7286909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9543765097/10000000000) ≤ Real.cos (7055/2048) ∧ Real.cos (7055/2048) ≤ (-1192970637/1250000000)) ∧ ((-373257363/1250000000) ≤ Real.sin (7055/2048) ∧ Real.sin (7055/2048) ≤ (-2986058903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (39/64) 78 128 (786493/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (3185781/8388608) :=
  rpow_hi 5 (by norm_num) (77/128) 77 128 (3185781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9514232041/10000000000) ≤ Real.cos (12227/2048) ∧ Real.cos (12227/2048) ≤ (4757116021/5000000000)) ∧ ((-615772317/2000000000) ≤ Real.sin (12227/2048) ∧ Real.sin (12227/2048) ≤ (-192428849/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (39/64) 78 128 (5630329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2854851/8388608) :=
  rpow_hi 6 (by norm_num) (77/128) 77 128 (2854851/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2493002071/10000000000) ≤ Real.cos (3733/2048) ∧ Real.cos (3733/2048) ≤ (-249300207/1000000000)) ∧ ((4842131263/5000000000) ≤ Real.sin (3733/2048) ∧ Real.sin (3733/2048) ≤ (9684262527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (39/64) 78 128 (2562761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2602021/8388608) :=
  rpow_hi 7 (by norm_num) (77/128) 77 128 (2602021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-2156043091/2500000000) ≤ Real.cos (7521/2048) ∧ Real.cos (7521/2048) ≤ (-8624172363/10000000000)) ∧ ((-5061980941/10000000000) ≤ Real.sin (7521/2048) ∧ Real.sin (7521/2048) ≤ (-253099047/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (39/64) 78 128 (1181243/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1200591/4194304) :=
  rpow_hi 8 (by norm_num) (77/128) 77 128 (1200591/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((5574590043/10000000000) ≤ Real.cos (5431/1024) ∧ Real.cos (5431/1024) ≤ (1393647511/2500000000)) ∧ ((-8302044679/10000000000) ≤ Real.sin (5431/1024) ∧ Real.sin (5431/1024) ≤ (-4151022339/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (39/64) 78 128 (2198863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (4473873/16777216) :=
  rpow_hi 9 (by norm_num) (77/128) 77 128 (4473873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((8870039417/10000000000) ≤ Real.cos (983/2048) ∧ Real.cos (983/2048) ≤ (4435019709/5000000000)) ∧ ((4617618513/10000000000) ≤ Real.sin (983/2048) ∧ Real.sin (983/2048) ≤ (2308809257/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (39/64) 78 128 (4124247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2099557/8388608) :=
  rpow_hi 10 (by norm_num) (77/128) 77 128 (2099557/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2274873919/10000000000) ≤ Real.cos (3687/2048) ∧ Real.cos (3687/2048) ≤ (-1137436959/5000000000)) ∧ ((9737810259/10000000000) ≤ Real.sin (3687/2048) ∧ Real.sin (3687/2048) ≤ (486890513/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (39/64) 78 128 (3891535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1982565/8388608) :=
  rpow_hi 11 (by norm_num) (77/128) 77 128 (1982565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9908023727/10000000000) ≤ Real.cos (1539/512) ∧ Real.cos (1539/512) ≤ (-4954011863/5000000000)) ∧ ((676584407/5000000000) ≤ Real.sin (1539/512) ∧ Real.sin (1539/512) ≤ (270633763/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (39/64) 78 128 (3690571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1881461/8388608) :=
  rpow_hi 12 (by norm_num) (77/128) 77 128 (1881461/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-5626954971/10000000000) ≤ Real.cos (8427/2048) ∧ Real.cos (8427/2048) ≤ (-562695497/1000000000)) ∧ ((-8266642473/10000000000) ≤ Real.sin (8427/2048) ∧ Real.sin (8427/2048) ≤ (-1033330309/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (39/64) 78 128 (3514879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (896507/4194304) :=
  rpow_hi 13 (by norm_num) (77/128) 77 128 (896507/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((4157108967/10000000000) ≤ Real.cos (10529/2048) ∧ Real.cos (10529/2048) ≤ (519638621/1250000000)) ∧ ((-9094968117/10000000000) ≤ Real.sin (10529/2048) ∧ Real.sin (10529/2048) ≤ (-2273742029/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (39/64) 78 128 (3359679/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (428709/2097152) :=
  rpow_hi 14 (by norm_num) (77/128) 77 128 (428709/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9826581831/10000000000) ≤ Real.cos (6243/1024) ∧ Real.cos (6243/1024) ≤ (1228322729/1250000000)) ∧ ((-1854262527/10000000000) ≤ Real.sin (6243/1024) ∧ Real.sin (6243/1024) ≤ (-927131263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (39/64) 78 128 (1610679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1645121/8388608) :=
  rpow_hi 15 (by norm_num) (77/128) 77 128 (1645121/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((3799881973/5000000000) ≤ Real.cos (1449/2048) ∧ Real.cos (1449/2048) ≤ (7599763947/10000000000)) ∧ ((6499506747/10000000000) ≤ Real.sin (1449/2048) ∧ Real.sin (1449/2048) ≤ (1624876687/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (39/64) 78 128 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1582475/8388608) :=
  rpow_hi 16 (by norm_num) (77/128) 77 128 (1582475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-392988661/400000000) ≤ Real.cos (3409/1024) ∧ Real.cos (3409/1024) ≤ (-2456179131/2500000000)) ∧ ((-116507531/625000000) ≤ Real.sin (3409/1024) ∧ Real.sin (3409/1024) ≤ (-372824099/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (77/128) 77 128 (11056851/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 76 128 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-139084973/156250000) ≤ Real.cos (5465/2048) ∧ Real.cos (5465/2048) ≤ (-8901438271/10000000000)) ∧ ((2278398379/5000000000) ≤ Real.sin (5465/2048) ∧ Real.sin (5465/2048) ≤ (4556796759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (77/128) 77 128 (4331831/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 76 128 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((9305076219/10000000000) ≤ Real.cos (3/8) ∧ Real.cos (3/8) ≤ (465253811/500000000)) ∧ ((366272529/1000000000) ≤ Real.sin (3/8) ∧ Real.sin (3/8) ≤ (3662725291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (77/128) 77 128 (910863/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 76 128 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-2367006597/2500000000) ≤ Real.cos (7105/2048) ∧ Real.cos (7105/2048) ≤ (-9468026387/10000000000)) ∧ ((-643629593/2000000000) ≤ Real.sin (7105/2048) ∧ Real.sin (7105/2048) ≤ (-804536991/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (77/128) 77 128 (6371557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 76 128 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((959485259/1000000000) ≤ Real.cos (12283/2048) ∧ Real.cos (12283/2048) ≤ (9594852591/10000000000)) ∧ ((-2817588289/10000000000) ≤ Real.sin (12283/2048) ∧ Real.sin (12283/2048) ≤ (-44024817/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (77/128) 77 128 (5709697/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 76 128 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-2775610311/10000000000) ≤ Real.cos (3793/2048) ∧ Real.cos (3793/2048) ≤ (-277561031/1000000000)) ∧ ((4803540033/5000000000) ≤ Real.sin (3793/2048) ∧ Real.sin (3793/2048) ≤ (9607080067/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (77/128) 77 128 (5204037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 76 128 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-4230900263/5000000000) ≤ Real.cos (7585/2048) ∧ Real.cos (7585/2048) ≤ (-338472021/400000000)) ∧ ((-1065794199/2000000000) ≤ Real.sin (7585/2048) ∧ Real.sin (7585/2048) ≤ (-2664485497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (77/128) 77 128 (4802359/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 76 128 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((292356033/500000000) ≤ Real.cos (5465/1024) ∧ Real.cos (5465/1024) ≤ (5847120661/10000000000)) ∧ ((-2028102253/2500000000) ≤ Real.sin (5465/1024) ∧ Real.sin (5465/1024) ≤ (-8112409011/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (77/128) 77 128 (1118467/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 76 128 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((4351126877/5000000000) ≤ Real.cos (1055/2048) ∧ Real.cos (1055/2048) ≤ (1740450751/2000000000)) ∧ ((4926538297/10000000000) ≤ Real.sin (1055/2048) ∧ Real.sin (1055/2048) ≤ (2463269149/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (77/128) 77 128 (4199109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 76 128 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-2629878227/10000000000) ≤ Real.cos (1881/1024) ∧ Real.cos (1881/1024) ≤ (-1314939113/5000000000)) ∧ ((9647991527/10000000000) ≤ Real.sin (1881/1024) ∧ Real.sin (1881/1024) ≤ (1205998941/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (77/128) 77 128 (3965125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 76 128 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-9951885631/10000000000) ≤ Real.cos (6233/2048) ∧ Real.cos (6233/2048) ≤ (-995188563/1000000000)) ∧ ((489890903/5000000000) ≤ Real.sin (6233/2048) ∧ Real.sin (6233/2048) ≤ (979781807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (77/128) 77 128 (3762917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 76 128 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-2651984459/5000000000) ≤ Real.cos (4253/1024) ∧ Real.cos (4253/1024) ≤ (-5303968917/10000000000)) ∧ ((-8477494543/10000000000) ≤ Real.sin (4253/1024) ∧ Real.sin (4253/1024) ≤ (-4238747271/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (77/128) 77 128 (3586023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 76 128 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((4517833933/10000000000) ≤ Real.cos (10611/2048) ∧ Real.cos (10611/2048) ≤ (2258916967/5000000000)) ∧ ((-4460638311/5000000000) ≤ Real.sin (10611/2048) ∧ Real.sin (10611/2048) ≤ (-8921276621/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (77/128) 77 128 (3429667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 76 128 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((1978869973/2000000000) ≤ Real.cos (6285/1024) ∧ Real.cos (6285/1024) ≤ (4947174933/5000000000)) ∧ ((-28995453/200000000) ≤ Real.sin (6285/1024) ∧ Real.sin (6285/1024) ≤ (-1449772649/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (77/128) 77 128 (3290237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((15:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1680297/8388608) :=
  rpow_hi 15 (by norm_num) (19/32) 76 128 (1680297/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((732021613/1000000000) ≤ Real.cos (1535/2048) ∧ Real.cos (1535/2048) ≤ (7320216131/10000000000)) ∧ ((851601761/1250000000) ≤ Real.sin (1535/2048) ∧ Real.sin (1535/2048) ≤ (6812814089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (3164945/16777216) ≤ (((16:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (77/128) 77 128 (3164945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((16:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3234253/16777216) :=
  rpow_hi 16 (by norm_num) (19/32) 76 128 (3234253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-195344619/10000000000) ≤ Real.cos (3257/2048) ∧ Real.cos (3257/2048) ≤ (-97672309/5000000000)) ∧ ((9998091841/10000000000) ≤ Real.sin (3257/2048) ∧ Real.sin (3257/2048) ≤ (4999045921/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (190725/1048576) ≤ (((17:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (77/128) 77 128 (190725/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((17:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (97497/524288) :=
  rpow_hi 17 (by norm_num) (19/32) 76 128 (97497/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-226773703/312500000) ≤ Real.cos (305/128) ∧ Real.cos (305/128) ≤ (-1451351699/2000000000)) ∧ ((6880367441/10000000000) ≤ Real.sin (305/128) ∧ Real.sin (305/128) ≤ (3440183721/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (368557/2097152) ≤ (((18:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (77/128) 77 128 (368557/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((18:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1507899/8388608) :=
  rpow_hi 18 (by norm_num) (19/32) 76 128 (1507899/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-9999614547/10000000000) ≤ Real.cos (401/128) ∧ Real.cos (401/128) ≤ (-4999807273/5000000000)) ∧ ((87800407/10000000000) ≤ Real.sin (401/128) ∧ Real.sin (401/128) ≤ (10975051/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (2854101/16777216) ≤ (((19:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (77/128) 77 128 (2854101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((19:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2920521/16777216) :=
  rpow_hi 19 (by norm_num) (19/32) 76 128 (2920521/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (39/64) 78 128 (746199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((17:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (3051605/16777216) :=
  rpow_hi 17 (by norm_num) (77/128) 77 128 (3051605/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (79/128) 79 128 (5468873/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((2:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5498571/8388608) :=
  rpow_hi 2 (by norm_num) (39/64) 78 128 (5498571/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (79/128) 79 128 (8516213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((3:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4294813/8388608) :=
  rpow_hi 3 (by norm_num) (39/64) 78 128 (4294813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (79/128) 79 128 (891345/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((4:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3604207/8388608) :=
  rpow_hi 4 (by norm_num) (39/64) 78 128 (3604207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (79/128) 79 128 (3106663/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((5:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (6291949/16777216) :=
  rpow_hi 5 (by norm_num) (39/64) 78 128 (6291949/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (79/128) 79 128 (86751/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((6:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2815167/8388608) :=
  rpow_hi 6 (by norm_num) (39/64) 78 128 (2815167/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (79/128) 79 128 (2524095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((7:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5125527/16777216) :=
  rpow_hi 7 (by norm_num) (39/64) 78 128 (5125527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (79/128) 79 128 (36319/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((8:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4724977/16777216) :=
  rpow_hi 8 (by norm_num) (39/64) 78 128 (4724977/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (79/128) 79 128 (4322879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((9:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4397731/16777216) :=
  rpow_hi 9 (by norm_num) (39/64) 78 128 (4397731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (79/128) 79 128 (4050719/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((10:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1031063/4194304) :=
  rpow_hi 10 (by norm_num) (39/64) 78 128 (1031063/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (79/128) 79 128 (3819311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((11:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (972885/4194304) :=
  rpow_hi 11 (by norm_num) (39/64) 78 128 (972885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (79/128) 79 128 (3619615/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((12:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (230661/1048576) :=
  rpow_hi 12 (by norm_num) (39/64) 78 128 (230661/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (79/128) 79 128 (1722573/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((13:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (878721/4194304) :=
  rpow_hi 13 (by norm_num) (39/64) 78 128 (878721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (79/128) 79 128 (205695/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((14:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (839921/4194304) :=
  rpow_hi 14 (by norm_num) (39/64) 78 128 (839921/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (79/128) 79 128 (385/2048) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((15:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3221363/16777216) :=
  rpow_hi 15 (by norm_num) (39/64) 78 128 (3221363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 80 128 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((2:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (10937751/16777216) :=
  rpow_hi 2 (by norm_num) (79/128) 79 128 (10937751/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 80 128 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((3:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (4258109/8388608) :=
  rpow_hi 3 (by norm_num) (79/128) 79 128 (4258109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 80 128 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((4:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (7130765/16777216) :=
  rpow_hi 4 (by norm_num) (79/128) 79 128 (7130765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 80 128 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((5:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (6213331/16777216) :=
  rpow_hi 5 (by norm_num) (79/128) 79 128 (6213331/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 80 128 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((6:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (5552069/16777216) :=
  rpow_hi 6 (by norm_num) (79/128) 79 128 (5552069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 80 128 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((7:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (5048195/16777216) :=
  rpow_hi 7 (by norm_num) (79/128) 79 128 (5048195/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 80 128 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((8:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (4648837/16777216) :=
  rpow_hi 8 (by norm_num) (79/128) 79 128 (4648837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 80 128 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((9:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1080721/4194304) :=
  rpow_hi 9 (by norm_num) (79/128) 79 128 (1080721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 80 128 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((10:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1012681/4194304) :=
  rpow_hi 10 (by norm_num) (79/128) 79 128 (1012681/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 80 128 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((11:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (954829/4194304) :=
  rpow_hi 11 (by norm_num) (79/128) 79 128 (954829/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 80 128 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((12:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (904905/4194304) :=
  rpow_hi 12 (by norm_num) (79/128) 79 128 (904905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 80 128 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((13:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3445151/16777216) :=
  rpow_hi 13 (by norm_num) (79/128) 79 128 (3445151/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 80 128 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((14:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3291125/16777216) :=
  rpow_hi 14 (by norm_num) (79/128) 79 128 (3291125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (79/128) 79 128 (3030761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((16:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 16 (by norm_num) (39/64) 78 128 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (2919455/16777216) ≤ (((17:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (79/128) 79 128 (2919455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((17:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2984801/16777216) :=
  rpow_hi 17 (by norm_num) (39/64) 78 128 (2984801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (77/128) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (14177/1024) ≤ t) (h4 : t ≤ (28385/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14177/1024) ≤ t ∧ t ≤ (28385/2048) := ⟨h3, h4⟩
  have hM : (-51/128) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1382107/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4913373789392570739/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1967498272021927309/204800000000000000) := imul_nn (4913373789392570739/512000000000000000) (1967498272021927309/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (868477/262144) (871299/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1699/512) (1411/262144) (by norm_num) hx2
  have hc2r : (-9853639081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-196691327/200000000) := cos_encl2 _ (1699/512) (isub (-9853639081/10000000000) (-196691327/200000000) (imul_py (-9844174017/10000000000) (-4922015707/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1183133/1250000000) (1183133/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-362292533/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170546391/1000000000) := sin_encl2 _ (1699/512) (iadd (-362292533/2000000000) (-170546391/1000000000) (imul_py (-70339041/400000000) (-35169011/200000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-662333/125000000) (662333/125000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9853639081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-196691327/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-362292533/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-170546391/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3246971023/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6446365921/10000000000) := imul_px (-3246971023/5000000000) (-6446365921/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1193826309/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1117898241/10000000000) := imul_px (-1193826309/10000000000) (-1117898241/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1753028977/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3553634079/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1193826309/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1117898241/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8663667/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7787513208217291253/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6236821962773907323/409600000000000000) := imul_nn (7787513208217291253/512000000000000000) (6236821962773907323/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2771871/1048576) (2789473/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5431/2048) (8801/1048576) (by norm_num) hx3
  have hc3r : (-4432023339/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8784772803/10000000000) := cos_encl2 _ (5431/2048) (isub (-4432023339/5000000000) (-8784772803/10000000000) (imul_py (-4412282579/5000000000) (-8824254323/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-493519/125000000) (493519/125000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (462970701/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778006929/10000000000) := sin_encl2 _ (5431/2048) (iadd (462970701/1000000000) (4778006929/10000000000) (imul_nn (1175943531/2500000000) (940787963/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-37033557/5000000000) (37033557/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4432023339/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8784772803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (462970701/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4778006929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4577347559/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2248819737/5000000000) := imul_px (-4577347559/10000000000) (-2248819737/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (592580863/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (154208619/625000000) := imul_nn (592580863/2500000000) (154208619/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-214257921/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-188801079/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1176497143/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1349439663/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7286909/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9826747578791733783/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (393499654404133403/20480000000000000) := imul_nn (9826747578791733783/512000000000000000) (393499654404133403/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (22499/65536) (23901/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (725/2048) (701/65536) (by norm_num) hx4
  have hc4r : (9342306193/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (294281323/312500000) := cos_encl2 _ (725/2048) (isub (9342306193/10000000000) (294281323/312500000) (imul_nn (9379385967/10000000000) (4689961281/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-18539887/5000000000) (18539887/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3366032271/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3566893601/10000000000) := sin_encl2 _ (725/2048) (iadd (3366032271/10000000000) (3566893601/10000000000) (imul_nn (173318189/500000000) (866640523/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-100331509/10000000000) (100331509/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9342306193/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (294281323/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3366032271/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3566893601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (401396537/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2045060369/5000000000) := imul_nn (401396537/1000000000) (2045060369/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1446231443/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1549221819/10000000000) := imul_nn (1446231443/10000000000) (1549221819/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (588535153/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3146115343/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1311364293/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1449330741/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3185781/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22817001284565008559/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913677902889343823/40960000000000000) := imul_nn (22817001284565008559/1024000000000000000) (913677902889343823/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3599353/1048576) (3624967/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7055/2048) (12807/1048576) (by norm_num) hx5
  have hc5r : (-4790117973/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9506582403/10000000000) := cos_encl2 _ (7055/2048) (isub (-4790117973/5000000000) (-9506582403/10000000000) (imul_py (-9543765097/10000000000) (-2385763313/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-36470849/10000000000) (36470849/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-620524731/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2869271429/10000000000) := sin_encl2 _ (7055/2048) (iadd (-620524731/2000000000) (-2869271429/10000000000) (imul_py (-373257363/1250000000) (-149291809/500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-116564751/10000000000) (116564751/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4790117973/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9506582403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-620524731/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2869271429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1819165567/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3565244919/10000000000) := imul_px (-1819165567/5000000000) (-3565244919/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-73643621/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-269015061/2500000000) := imul_px (-73643621/625000000) (-269015061/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-695655369/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-52391197/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (28888613/200000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (911300619/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2854851/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25401773995232894417/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2034363701362544153/81920000000000000) := imul_nn (25401773995232894417/1024000000000000000) (2034363701362544153/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1561445/262144) (1568667/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12227/2048) (3611/262144) (by norm_num) hx6
  have hc6r : (2367729617/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778321483/5000000000) := cos_encl2 _ (12227/2048) (isub (2367729617/2500000000) (4778321483/5000000000) (imul_nn (594583087/625000000) (4757116021/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-10602731/2500000000) (10602731/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-50154983/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1473756077/5000000000) := sin_encl2 _ (12227/2048) (iadd (-50154983/156250000) (-1473756077/5000000000) (imul_py (-615772317/2000000000) (-3078569481/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-131057327/10000000000) (131057327/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2367729617/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4778321483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-50154983/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1473756077/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3178381139/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3252362219/10000000000) := imul_nn (3178381139/10000000000) (3252362219/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-546207441/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-494583343/5000000000) := imul_px (-546207441/5000000000) (-494583343/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (248272577/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2833232643/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (44001971/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (104179319/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2602021/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27587168183143931083/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2761732979048017527/102400000000000000) := imul_nn (27587168183143931083/1024000000000000000) (2761732979048017527/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (473917/262144) (481731/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3733/2048) (3907/262144) (by norm_num) hx7
  have hc7r : (-527467307/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7338721/31250000) := cos_encl2 _ (3733/2048) (isub (-527467307/2000000000) (-7338721/31250000) (imul_py (-2493002071/10000000000) (-38948831/156250000) pt15.1 hd7.1 (by norm_num)) (imul_px (-1127613/78125000) (1127613/78125000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (602876949/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860709143/5000000000) := sin_encl2 _ (3733/2048) (iadd (602876949/625000000) (4860709143/5000000000) (imul_nn (9683186943/10000000000) (9684262527/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-37155759/10000000000) (37155759/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-527467307/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-7338721/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (602876949/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4860709143/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-818062431/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-358722457/5000000000) := imul_px (-818062431/10000000000) (-358722457/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1473454983/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3015438859/10000000000) := imul_nn (1473454983/5000000000) (3015438859/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1664663339/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2115787729/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1649462867/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3848873411/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1200591/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29480242736381779477/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11804989632121487179/409600000000000000) := imul_nn (29480242736381779477/1024000000000000000) (11804989632121487179/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (59909/16384) (60427/16384) hx8r (by norm_num)
  have hd8 := dtrig _ (7521/2048) (259/16384) (by norm_num) hx8
  have hc8r : (-8704192693/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-427153723/500000000) := cos_encl2 _ (7521/2048) (isub (-8704192693/10000000000) (-427153723/500000000) (imul_py (-2156043091/2500000000) (-8623094789/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-80020329/10000000000) (80020329/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-81223637/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1231254157/2500000000) := sin_encl2 _ (7521/2048) (iadd (-81223637/156250000) (-1231254157/2500000000) (imul_py (-5061980941/10000000000) (-1012269691/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-136331827/10000000000) (136331827/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8704192693/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-427153723/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-81223637/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1231254157/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2491515973/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-150374277/625000000) := imul_px (-2491515973/10000000000) (-150374277/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-1487981683/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-6935169/50000000) := imul_px (-1487981683/10000000000) (-6935169/50000000) hp8 hs8 (by norm_num)
  have hS8 : (-413426317/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-290200703/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1810944051/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2461839611/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4473873/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7787513208220580317/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12473643925542779147/409600000000000000) := imul_nn (7787513208220580317/256000000000000000) (12473643925542779147/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5543743/1048576) (5578945/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5431/1024) (17601/1048576) (by norm_num) hx9
  have hc9r : (5434449721/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (228557801/400000000) := cos_encl2 _ (5431/1024) (isub (5434449721/10000000000) (228557801/400000000) (imul_nn (2786902351/5000000000) (1393647511/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-139354981/10000000000) (139354981/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8395617639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4103651069/5000000000) := sin_encl2 _ (5431/1024) (iadd (-8395617639/10000000000) (-4103651069/5000000000) (imul_py (-8302044679/10000000000) (-4150437549/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-584831/62500000) (584831/62500000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5434449721/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (228557801/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8395617639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4103651069/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (178063071/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (761850607/5000000000) := imul_nn (178063071/1250000000) (761850607/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-559701429/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2151338219/10000000000) := imul_px (-559701429/2500000000) (-2151338219/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (298825967/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1233500511/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-85572333/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (19406337/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2099557/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3264374886336332047/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6535887786466131513/204800000000000000) := imul_nn (3264374886336332047/102400000000000000) (6535887786466131513/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (242413/524288) (260883/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (983/2048) (9235/524288) (by norm_num) hx10
  have hc10r : (2196831741/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790275167/2000000000) := cos_encl2 _ (983/2048) (isub (2196831741/2500000000) (1790275167/2000000000) (imul_nn (8868663381/10000000000) (4435019709/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-81336417/10000000000) (81336417/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4460662059/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4773858623/10000000000) := sin_encl2 _ (983/2048) (iadd (4460662059/10000000000) (4773858623/10000000000) (imul_nn (577112771/1250000000) (2308809257/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-156240109/10000000000) (156240109/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2196831741/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1790275167/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4460662059/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4773858623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2160138301/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (35006411/156250000) := imul_nn (2160138301/10000000000) (35006411/156250000) hp10 hc10 (by norm_num)
  have hi10 : (1096539027/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (597416657/5000000000) := imul_nn (1096539027/10000000000) (597416657/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (551558047/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (694782163/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (334338681/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (752667353/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1982565/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16997480641224610909/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13612851463681416051/409600000000000000) := imul_nn (16997480641224610909/512000000000000000) (13612851463681416051/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1868567/1048576) (1906921/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3687/2048) (19177/1048576) (by norm_num) hx11
  have hc11r : (-2452964957/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2096402437/10000000000) := cos_encl2 _ (3687/2048) (isub (-2452964957/10000000000) (-2096402437/10000000000) (imul_py (-2274873919/10000000000) (-90979739/400000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-89045519/5000000000) (89045519/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2423644363/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2444853637/2500000000) := sin_encl2 _ (3687/2048) (iadd (2423644363/2500000000) (2444853637/2500000000) (imul_nn (486809087/500000000) (486890513/500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-650067/156250000) (650067/156250000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2452964957/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2096402437/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2423644363/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2444853637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-4529173/78125000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-486268011/10000000000) := imul_px (-4529173/78125000) (-486268011/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (449738353/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (46225369/200000000) := imul_nn (449738353/2000000000) (46225369/200000000) hp11 hs11 (by norm_num)
  have hS11 : (2178056091/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (746910701/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2917369127/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (954150789/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1881461/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35228521574031192151/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14106815050851545561/409600000000000000) := imul_nn (35228521574031192151/1024000000000000000) (14106815050851545561/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3132015/1048576) (3171729/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1539/512) (19857/1048576) (by norm_num) hx12
  have hc12r : (-1986729767/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9880622039/10000000000) := cos_encl2 _ (1539/512) (isub (-1986729767/2000000000) (-9880622039/10000000000) (imul_py (-9908023727/10000000000) (-9906247147/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-6406277/2500000000) (6406277/2500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (291324209/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (19259977/125000000) := sin_encl2 _ (1539/512) (iadd (291324209/2500000000) (19259977/125000000) (imul_nn (1352926181/10000000000) (270633763/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-37525869/2000000000) (37525869/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1986729767/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9880622039/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (291324209/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (19259977/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1113997273/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2173491547/10000000000) := imul_px (-1113997273/5000000000) (-2173491547/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (256336373/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (345581967/10000000000) := imul_nn (256336373/10000000000) (345581967/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-9987691/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (814151257/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (6347411/20000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4162185123/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (896507/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36363287040718912023/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1456121750231421511/40960000000000000) := imul_nn (36363287040718912023/1024000000000000000) (1456121750231421511/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4294015/1048576) (4335233/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8427/2048) (20609/1048576) (by norm_num) hx13
  have hc13r : (-1447357457/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5463393293/10000000000) := cos_encl2 _ (8427/2048) (isub (-1447357457/2500000000) (-5463393293/10000000000) (imul_py (-5626954971/10000000000) (-112517363/200000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-162474857/10000000000) (162474857/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2094309047/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4077226047/5000000000) := sin_encl2 _ (8427/2048) (iadd (-2094309047/2500000000) (-4077226047/5000000000) (imul_py (-8266642473/10000000000) (-8265045809/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-22118743/2000000000) (22118743/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1447357457/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5463393293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2094309047/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4077226047/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-38670483/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1144597909/10000000000) := imul_px (-38670483/312500000) (-1144597909/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-358116669/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-427095777/2500000000) := imul_px (-358116669/2000000000) (-427095777/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1287393911/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-82611663/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (276624431/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (490760403/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (428709/2097152) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (467673947024277683/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1872741057528861863/51200000000000000) := imul_nn (467673947024277683/12800000000000000) (1872741057528861863/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5369859/1048576) (5411837/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10529/2048) (20989/1048576) (by norm_num) hx14
  have hc14r : (198711259/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2169579973/5000000000) := cos_encl2 _ (10529/2048) (isub (198711259/500000000) (2169579973/5000000000) (imul_nn (2078138079/5000000000) (519638621/1250000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-91025489/5000000000) (91025489/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9178179597/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-563120913/625000000) := sin_encl2 _ (10529/2048) (iadd (-9178179597/10000000000) (-563120913/625000000) (imul_py (-9094968117/10000000000) (-1136643261/1250000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-2080287/250000000) (2080287/250000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (198711259/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2169579973/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9178179597/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-563120913/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (795848421/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (110878761/1250000000) := imul_nn (795848421/10000000000) (110878761/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-938121843/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-180426169/1000000000) := imul_px (-938121843/5000000000) (-180426169/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-49154549/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (139145859/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-493121531/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (25981613/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1645121/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (38392027701012718967/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60053128873680943/1600000000000000) := imul_nn (38392027701012718967/1024000000000000000) (60053128873680943/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6371225/1048576) (6414439/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6243/1024) (21607/1048576) (by norm_num) hx15
  have hc15r : (9786286593/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4932395421/5000000000) := cos_encl2 _ (6243/1024) (isub (9786286593/10000000000) (4932395421/5000000000) (imul_nn (9824495603/10000000000) (1228322729/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-3820901/1000000000) (3820901/1000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-82269979/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1651381909/10000000000) := sin_encl2 _ (6243/1024) (iadd (-82269979/400000000) (-1651381909/10000000000) (imul_py (-1854262527/10000000000) (-1853868857/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-50621737/2500000000) (50621737/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9786286593/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4932395421/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-82269979/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1651381909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (187904433/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (120913793/625000000) := imul_nn (187904433/1000000000) (120913793/625000000) hp15 hc15 (by norm_num)
  have hi15 : (-201678381/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-317078371/10000000000) := imul_px (-201678381/5000000000) (-317078371/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (34687471/250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (622801031/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-896478293/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (166230977/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1582475/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (19653495157590031517/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3934996544040079413/102400000000000000) := imul_nn (19653495157590031517/512000000000000000) (3934996544040079413/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (719787/1048576) (763989/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1449/2048) (22101/1048576) (by norm_num) hx16
  have hc16r : (3730542371/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3868377533/5000000000) := cos_encl2 _ (1449/2048) (isub (3730542371/5000000000) (3868377533/5000000000) (imul_nn (7598075861/10000000000) (7599763947/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-136991119/10000000000) (136991119/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1584470411/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6659688159/10000000000) := sin_encl2 _ (1449/2048) (iadd (1584470411/2500000000) (6659688159/10000000000) (imul_nn (1299612611/2000000000) (1624876687/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-160181411/10000000000) (160181411/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3730542371/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3868377533/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1584470411/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6659688159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (275467867/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (729752867/5000000000) := imul_nn (275467867/2000000000) (729752867/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1169992567/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1256321671/10000000000) := imul_nn (1169992567/10000000000) (1256321671/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (110593527/400000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1975354929/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (136757137/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (12710269/80000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-19676387/125000000) (-16875233/156250000) hM hS16 (by norm_num)
  have e2 := imul_nn (1893365167/5000000000) (11010161913/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (275467867/125000000) (729752867/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (12125024367/5000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (22146200329/5000000000) := iadd (12125024367/5000000000) (22146200329/5000000000) (iadd (1106309687/5000000000) (10470154457/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19139214261/5000000000) (213891791/39062500) hT hS16 (by norm_num)
  have f2 := imul_py (-9891109/156250000) (-106841513/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (1169992567/625000000) (1256321671/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (18284123299/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (91673621/25000000) := isub (18284123299/10000000000) (91673621/25000000) (isub (7677054007/2000000000) (865458273/156250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (77/128) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (13/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-72690227/1250000000) (-538023177/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (1619822717/1000000000) (8706223299/5000000000) hT hi16 (by norm_num)
  have hY := iadd (7808352677/5000000000) (16874423421/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4767221619/2500000000) (5057137483/2500000000) hT hr16 (by norm_num)
  have v2 := imul_py (-250282833/5000000000) (-228514173/5000000000) hM hi16 (by norm_num)
  have hYI := isub (9762957411/5000000000) (10364557799/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-606994629/2500000000) (-469970703/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-961693040133/5000000000) (-959557194709/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2812210083/1000000000) (1894903183/625000000) hT h2s (by norm_num)
  have g1 := imul_py (-56143860257/2000000000) (-26432717369/1000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (3290264893/10000000000) (1904486347/5000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-34678629549/1250000000) (-65129550249/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (774673513/2000000000) (2212497649/5000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-120819580717/5000000000) (-56133739271/2500000000) hw hi16 (by norm_num)
  have hZI := isub (228408324649/10000000000) (61516039183/2500000000) g3 g4 (by norm_num)
  have hPR2 : (114943153/80000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (35127182351/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (910919219/1000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (28188075139/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (114943153/80000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (910919219/1000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (77/128) (39/64) (28385/2048) (1582475/8388608) (114943153/80000000) (910919219/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (77/128)) (h3 : (28385/2048) ≤ t) (h4 : t ≤ (111/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28385/2048) ≤ t ∧ t ≤ (111/8) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-51/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp46 rp47 h1 h2
  have hx2r : (1967498272016761239/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (38469668521126287/4000000000000000) := imul_nn (1967498272016761239/204800000000000000) (38469668521126287/4000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3485193/1048576) (3496439/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3409/1024) (5623/1048576) (by norm_num) hx2
  have hc2r : (-2458678223/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4907289447/5000000000) := cos_encl2 _ (3409/1024) (isub (-2458678223/2500000000) (-4907289447/5000000000) (imul_py (-392988661/400000000) (-9824575261/10000000000) pt45.1 hd2.1 (by norm_num)) (imul_nx (-9996367/10000000000) (9996367/10000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-479201411/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-56606517/312500000) := sin_encl2 _ (3409/1024) (iadd (-479201411/2500000000) (-56606517/312500000) (imul_py (-116507531/625000000) (-466023423/2500000000) pt45.2 hd2.1 (by norm_num)) (imul_nx (-13171287/2500000000) (13171287/2500000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2458678223/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4907289447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-479201411/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-56606517/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1303332459/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-202131153/312500000) := imul_px (-1303332459/2000000000) (-202131153/312500000) hp2 hc2 (by norm_num)
  have hi2 : (-1270110801/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-11937901/100000000) := imul_px (-1270110801/10000000000) (-11937901/100000000) hp2 hs2 (by norm_num)
  have hS2 : (696667541/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (110368847/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1270110801/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-11937901/100000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp49 rp50 h1 h2
  have hx3r : (3118410981381784753/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (121945964042258889/8000000000000000) := imul_nn (3118410981381784753/204800000000000000) (121945964042258889/8000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1394625/524288) (1403455/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5465/2048) (4415/524288) (by norm_num) hx3
  have hc3r : (-2234952701/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-553921883/625000000) := cos_encl2 _ (5465/2048) (isub (-2234952701/2500000000) (-553921883/625000000) (imul_py (-139084973/156250000) (-445056133/500000000) pt48.1 hd3.1 (by norm_num)) (imul_px (-9593133/2500000000) (9593133/2500000000) pt48.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (179267067/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (185270211/400000000) := sin_encl2 _ (5465/2048) (iadd (179267067/400000000) (185270211/400000000) (imul_nn (4556635191/10000000000) (4556796759/10000000000) pt48.2 hd3.1 (by norm_num)) (imul_nx (-18739629/2500000000) (18739629/2500000000) pt48.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2234952701/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-553921883/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (179267067/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (185270211/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2328132657/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-915335077/2000000000) := imul_px (-2328132657/5000000000) (-915335077/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2314313167/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2412431527/10000000000) := imul_nn (2314313167/10000000000) (2412431527/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1172927609/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1044872281/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (522101183/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1218641427/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp52 rp53 h1 h2
  have hx4r : (3934996544036162283/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7693933704220329/400000000000000) := imul_nn (3934996544036162283/204800000000000000) (7693933704220329/400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (95497/262144) (101111/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (3/8) (2807/262144) (by norm_num) hx4
  have hc4r : (4632661417/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9344296153/10000000000) := cos_encl2 _ (3/8) (isub (4632661417/5000000000) (9344296153/10000000000) (imul_nn (9304542767/10000000000) (465253811/500000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-39219933/10000000000) (39219933/10000000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3562877899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3762362701/10000000000) := sin_encl2 _ (3/8) (iadd (3562877899/10000000000) (3762362701/10000000000) (imul_nn (3662515309/10000000000) (3662725291/10000000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-9963741/1000000000) (9963741/1000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4632661417/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9344296153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3562877899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3762362701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1006059617/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4102736491/10000000000) := imul_nn (1006059617/2500000000) (4102736491/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (773738301/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (66076599/400000000) := imul_nn (773738301/5000000000) (66076599/400000000) hp4 hs4 (by norm_num)
  have hS4 : (2851310859/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (305786421/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (323959871/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1435278201/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp55 rp56 h1 h2
  have hx5r : (9136779028883089059/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (17864760828028389/800000000000000) := imul_nn (9136779028883089059/409600000000000000) (17864760828028389/800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (885/256) (3565/1024) hx5r (by norm_num)
  have hd5 := dtrig _ (7105/2048) (25/2048) (by norm_num) hx5
  have hc5r : (-9507310421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9428036931/10000000000) := cos_encl2 _ (7105/2048) (isub (-9507310421/10000000000) (-9428036931/10000000000) (imul_py (-2367006597/2500000000) (-2366830241/2500000000) pt54.1 hd5.1 (by norm_num)) (imul_nx (-39284033/10000000000) (39284033/10000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3333724459/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3102331699/10000000000) := sin_encl2 _ (7105/2048) (iadd (-3333724459/10000000000) (-3102331699/10000000000) (imul_py (-643629593/2000000000) (-3217908193/10000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-57788247/5000000000) (57788247/5000000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9507310421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9428036931/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3333724459/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3102331699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-914080399/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3580526989/10000000000) := imul_px (-914080399/2500000000) (-3580526989/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1282083807/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1178186133/10000000000) := imul_px (-1282083807/10000000000) (-1178186133/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-805010737/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-522662779/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1309595161/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1692370269/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp58 rp59 h1 h2
  have hx6r : (10171818506802365917/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (39777060216882579/1600000000000000) := imul_nn (10171818506802365917/409600000000000000) (39777060216882579/1600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6274661/1048576) (6303131/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12283/2048) (14235/1048576) (by norm_num) hx6
  have hc6r : (9555718123/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9633102913/10000000000) := cos_encl2 _ (12283/2048) (isub (9555718123/10000000000) (9633102913/10000000000) (imul_nn (1918793689/2000000000) (9594852591/10000000000) pt57.1 hd6.1 (by norm_num)) (imul_nx (-19125161/5000000000) (19125161/5000000000) pt57.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-184240233/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343536607/5000000000) := sin_encl2 _ (12283/2048) (iadd (-184240233/625000000) (-1343536607/5000000000) (imul_py (-2817588289/10000000000) (-2817328653/10000000000) pt57.2 hd6.1 (by norm_num)) (imul_px (-130255439/10000000000) (130255439/10000000000) pt57.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9555718123/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9633102913/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-184240233/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1343536607/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (203252789/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (664919569/2000000000) := imul_nn (203252789/625000000) (664919569/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1017366367/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-114309593/1250000000) := imul_px (-1017366367/10000000000) (-114309593/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2447033887/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1400967533/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (146114397/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (31115741/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp61 rp62 h1 h2
  have hx7r : (11046931916181709583/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (53999006636309661/2000000000000000) := imul_nn (11046931916181709583/409600000000000000) (53999006636309661/2000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1926553/1048576) (1957479/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3793/2048) (15463/1048576) (by norm_num) hx7
  have hc7r : (-364660339/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2633636111/10000000000) := cos_encl2 _ (3793/2048) (isub (-364660339/1250000000) (-2633636111/10000000000) (imul_py (-2775610311/10000000000) (-86728391/312500000) pt60.1 hd7.1 (by norm_num)) (imul_px (-141672401/10000000000) (141672401/10000000000) pt60.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9565104469/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4824005533/5000000000) := sin_encl2 _ (3793/2048) (iadd (9565104469/10000000000) (4824005533/5000000000) (imul_nn (2401508867/2500000000) (9607080067/10000000000) pt60.2 hd7.1 (by norm_num)) (imul_nx (-40930999/10000000000) (40930999/10000000000) pt60.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-364660339/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2633636111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9565104469/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4824005533/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-918759383/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-816913829/10000000000) := imul_px (-918759383/10000000000) (-816913829/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1483474897/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3038512743/10000000000) := imul_nn (1483474897/5000000000) (3038512743/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (191034313/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1985021237/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (814794647/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (954101567/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp64 rp65 h1 h2
  have hx8r : (11804989632111120977/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (230818011126560697/8000000000000000) := imul_nn (11804989632111120977/409600000000000000) (230818011126560697/8000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3866845/1048576) (3900195/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7585/2048) (16675/1048576) (by norm_num) hx8
  have hc8r : (-854654459/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2093996627/2500000000) := cos_encl2 _ (7585/2048) (isub (-854654459/1000000000) (-2093996627/2500000000) (imul_py (-4230900263/5000000000) (-2115182643/2500000000) pt63.1 hd8.1 (by norm_num)) (imul_nx (-662063/78125000) (662063/78125000) pt63.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5463534941/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-207749329/400000000) := sin_encl2 _ (7585/2048) (iadd (-5463534941/10000000000) (-207749329/400000000) (imul_py (-1065794199/2000000000) (-5328297171/10000000000) pt63.2 hd8.1 (by norm_num)) (imul_nx (-67281973/5000000000) (67281973/5000000000) pt63.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-854654459/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2093996627/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5463534941/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-207749329/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-497291541/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2397566687/10000000000) := imul_px (-497291541/2000000000) (-2397566687/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-397378391/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1486669271/10000000000) := imul_px (-397378391/2500000000) (-1486669271/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-958183201/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-8250909/200000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6522129/39062500) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2329736997/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp67 rp68 h1 h2
  have hx9r : (3118410981383101817/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (243891928084419321/8000000000000000) := imul_nn (3118410981383101817/102400000000000000) (243891928084419321/8000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1394625/262144) (1403455/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5465/1024) (4415/262144) (by norm_num) hx9
  have hc9r : (2854831553/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5983748949/10000000000) := cos_encl2 _ (5465/1024) (isub (2854831553/5000000000) (5983748949/10000000000) (imul_nn (2923145697/5000000000) (5847120661/10000000000) pt66.1 hd9.1 (by norm_num)) (imul_nx (-2134817/156250000) (2134817/156250000) pt66.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4105442783/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8012781917/10000000000) := sin_encl2 _ (5465/1024) (iadd (-4105442783/5000000000) (-8012781917/10000000000) (imul_py (-2028102253/2500000000) (-8111258471/10000000000) pt66.2 hd9.1 (by norm_num)) (imul_px (-49238277/5000000000) (49238277/5000000000) pt66.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2854831553/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5983748949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4105442783/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8012781917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1522557679/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (811637463/5000000000) := imul_nn (1522557679/10000000000) (811637463/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1113726927/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2136714971/10000000000) := imul_px (-1113726927/5000000000) (-2136714971/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (282187239/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (302682369/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-55778883/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (96511013/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp70 rp71 h1 h2
  have hx10r : (1307177557292188547/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (127793472661219059/4000000000000000) := imul_nn (1307177557292188547/40960000000000000) (127793472661219059/4000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (521755/1048576) (558565/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1055/2048) (18405/1048576) (by norm_num) hx10
  have hc10r : (8614440781/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8788726207/10000000000) := cos_encl2 _ (1055/2048) (isub (8614440781/10000000000) (8788726207/10000000000) (imul_nn (8700913233/10000000000) (1740450751/2000000000) pt69.1 hd10.1 (by norm_num)) (imul_px (-21618113/2500000000) (21618113/2500000000) pt69.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4773034169/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5079283527/10000000000) := sin_encl2 _ (1055/2048) (iadd (4773034169/10000000000) (5079283527/10000000000) (imul_nn (2462889699/5000000000) (2463269149/5000000000) pt69.2 hd10.1 (by norm_num)) (imul_px (-152745229/10000000000) (152745229/10000000000) pt69.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8614440781/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8788726207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4773034169/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5079283527/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2156077373/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2239629553/10000000000) := imul_nn (2156077373/10000000000) (2239629553/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (59731277/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (40448529/312500000) := imul_nn (59731277/500000000) (40448529/312500000) hp10 hs10 (by norm_num)
  have hS10 : (2720451851/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3450359029/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (63683671/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (743687477/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp73 rp74 h1 h2
  have hx11r : (6806425731835516409/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (266166375280718193/8000000000000000) := imul_nn (6806425731835516409/204800000000000000) (266166375280718193/8000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1906909/1048576) (1945379/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1881/1024) (19235/1048576) (by norm_num) hx11
  have hc11r : (-561372053/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2452453711/10000000000) := cos_encl2 _ (1881/1024) (isub (-561372053/2000000000) (-2452453711/10000000000) (imul_py (-2629878227/10000000000) (-2629435749/10000000000) pt72.1 hd11.1 (by norm_num)) (imul_px (-88491019/5000000000) (88491019/5000000000) pt72.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9598125963/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9696233819/10000000000) := sin_encl2 _ (1881/1024) (iadd (9598125963/10000000000) (9696233819/10000000000) (imul_nn (4823184127/5000000000) (1205998941/1250000000) pt72.2 hd11.1 (by norm_num)) (imul_nx (-48242291/10000000000) (48242291/10000000000) pt72.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-561372053/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2452453711/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9598125963/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9696233819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-675918283/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-72451573/1250000000) := imul_px (-675918283/10000000000) (-72451573/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (1134209907/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (466988813/2000000000) := imul_nn (1134209907/5000000000) (466988813/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (31945837/156250000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (574149289/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (726314131/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3822319019/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp76 rp77 h1 h2
  have hx12r : (14106815050841156651/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (275824638126567123/8000000000000000) := imul_nn (14106815050841156651/409600000000000000) (275824638126567123/8000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (24777/8192) (25087/8192) hx12r (by norm_num)
  have hd12 := dtrig _ (6233/2048) (155/8192) (by norm_num) hx12
  have hc12r : (-623151499/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9931565887/10000000000) := cos_encl2 _ (6233/2048) (isub (-623151499/625000000) (-9931565887/10000000000) (imul_py (-9951885631/10000000000) (-124376303/125000000) pt75.1 hd12.1 (by norm_num)) (imul_px (-18538353/10000000000) (18538353/10000000000) pt75.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (395653903/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (46723217/400000000) := sin_encl2 _ (6233/2048) (iadd (395653903/5000000000) (46723217/400000000) (imul_nn (122450803/1250000000) (979781807/10000000000) pt75.2 hd12.1 (by norm_num)) (imul_nx (-94149309/5000000000) (94149309/5000000000) pt75.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-623151499/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9931565887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (395653903/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (46723217/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1140040043/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1113762203/5000000000) := imul_px (-1140040043/5000000000) (-1113762203/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (35496063/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (66780433/2500000000) := imul_nn (35496063/2000000000) (66780433/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-117773259/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (643222039/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3082736839/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4089440751/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp79 rp80 h1 h2
  have hx13r : (14561217502303820523/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (28470937867832973/800000000000000) := imul_nn (14561217502303820523/409600000000000000) (28470937867832973/800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (541837/131072) (546931/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4253/1024) (2547/131072) (by norm_num) hx13
  have hc13r : (-683588021/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5138232263/10000000000) := cos_encl2 _ (4253/1024) (isub (-683588021/1250000000) (-5138232263/10000000000) (imul_py (-2651984459/5000000000) (-5302967513/10000000000) pt78.1 hd13.1 (by norm_num)) (imul_nx (-658941/40000000) (658941/40000000) pt78.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2145140407/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8372826883/10000000000) := sin_encl2 _ (4253/1024) (iadd (-2145140407/2500000000) (-8372826883/10000000000) (imul_py (-8477494543/10000000000) (-529743373/625000000) pt78.2 hd13.1 (by norm_num)) (imul_nx (-20613417/2000000000) (20613417/2000000000) pt78.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-683588021/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5138232263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2145140407/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8372826883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1192561787/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2745661/25000000) := imul_px (-1192561787/10000000000) (-2745661/25000000) hp13 hc13 (by norm_num)
  have hi13 : (-93558269/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-894819193/5000000000) := imul_px (-93558269/500000000) (-894819193/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-285621661/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-455042361/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1211571459/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (459960473/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp82 rp83 h1 h2
  have hx14r : (187274105752756183/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (36616920448424109/1000000000000000) := imul_nn (187274105752756183/5120000000000000) (36616920448424109/1000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2705873/524288) (2726959/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10611/2048) (10543/524288) (by norm_num) hx14
  have hc14r : (2168760473/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2348616731/5000000000) := cos_encl2 _ (10611/2048) (isub (2168760473/5000000000) (2348616731/5000000000) (imul_nn (2258460237/5000000000) (2258916967/5000000000) pt81.1 hd14.1 (by norm_num)) (imul_nx (-22424941/1250000000) (22424941/1250000000) pt81.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9012126543/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8828622911/10000000000) := sin_encl2 _ (10611/2048) (iadd (-9012126543/10000000000) (-8828622911/10000000000) (imul_py (-4460638311/5000000000) (-139366763/156250000) pt81.2 hd14.1 (by norm_num)) (imul_px (-90849921/10000000000) (90849921/10000000000) pt81.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2168760473/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2348616731/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9012126543/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8828622911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (443346871/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (245057999/2500000000) := imul_nn (443346871/5000000000) (245057999/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-940338059/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-225597893/1250000000) := imul_px (-940338059/5000000000) (-225597893/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-541414563/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (105037927/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-669104659/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (495019221/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp85 rp86 h1 h2
  have hx15r : (15373600991651915467/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1174193641884549/31250000000000) := imul_nn (15373600991651915467/409600000000000000) (1174193641884549/31250000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6414259/1048576) (6457421/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6285/1024) (21581/1048576) (by norm_num) hx15
  have hc15r : (394496647/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9924187993/10000000000) := cos_encl2 _ (6285/1024) (isub (394496647/400000000) (9924187993/10000000000) (imul_nn (4946127151/5000000000) (4947174933/5000000000) pt84.1 hd15.1 (by norm_num)) (imul_nx (-29838127/10000000000) (29838127/10000000000) pt84.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1653410693/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1245827553/10000000000) := sin_encl2 _ (6285/1024) (iadd (-1653410693/10000000000) (-1245827553/10000000000) (imul_py (-28995453/200000000) (-362366399/2500000000) pt84.2 hd15.1 (by norm_num)) (imul_px (-203638043/10000000000) (203638043/10000000000) pt84.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394496647/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9924187993/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1653410693/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1245827553/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1934152043/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (49697111/250000000) := imul_nn (1934152043/10000000000) (49697111/250000000) hp15 hc15 (by norm_num)
  have hi15 : (-66237951/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-122161743/5000000000) := imul_px (-66237951/2000000000) (-122161743/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (34818437/250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (100522963/400000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-500147207/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (50139147/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3164945/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3234253/16777216) := rpow_mid 16 (by norm_num) rp88 rp89 h1 h2
  have hx16r : (7869993088074953017/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (76939337042178759/2000000000000000) := imul_nn (7869993088074953017/204800000000000000) (76939337042178759/2000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (190961/262144) (201999/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1535/2048) (5519/262144) (by norm_num) hx16
  have hc16r : (14350323/20000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7463648447/10000000000) := cos_encl2 _ (1535/2048) (isub (14350323/20000000) (7463648447/10000000000) (imul_nn (914824227/1250000000) (7320216131/10000000000) pt87.1 hd16.1 (by norm_num)) (imul_px (-35858079/2500000000) (35858079/2500000000) pt87.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3328594707/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (69669289/100000000) := sin_encl2 _ (1535/2048) (iadd (3328594707/5000000000) (69669289/100000000) (imul_nn (272452169/400000000) (6812814089/10000000000) pt87.2 hd16.1 (by norm_num)) (imul_px (-154114811/10000000000) (154114811/10000000000) pt87.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (14350323/20000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (7463648447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3328594707/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (69669289/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (338390343/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (719408017/5000000000) := imul_nn (338390343/2500000000) (719408017/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1255848309/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (671530089/5000000000) := imul_nn (1255848309/10000000000) (671530089/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (686574713/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3951890109/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (51110779/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1593755913/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (190725/1048576) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (97497/524288) := rpow_mid 17 (by norm_num) rp91 rp92 h1 h2
  have hx17r : (4021038038550450463/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (314486681190339321/8000000000000000) := imul_nn (4021038038550450463/102400000000000000) (314486681190339321/8000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1645041/1048576) (1690127/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3257/2048) (22543/1048576) (by norm_num) hx17
  have hc17r : (-205145199/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3929261/2000000000) := cos_encl2 _ (3257/2048) (isub (-205145199/5000000000) (3929261/2000000000) (imul_py (-195344619/10000000000) (-97649737/5000000000) pt90.1 hd17.1 (by norm_num)) (imul_px (-214945779/10000000000) (214945779/10000000000) pt90.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9991581663/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5001145747/5000000000) := sin_encl2 _ (3257/2048) (iadd (9991581663/10000000000) (5001145747/5000000000) (imul_nn (1999156263/2000000000) (4999045921/5000000000) pt90.2 hd17.1 (by norm_num)) (imul_nx (-1049913/2500000000) (1049913/2500000000) pt90.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-205145199/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (3929261/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9991581663/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (5001145747/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-76297919/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (1826721/5000000000) := imul_px (-76297919/10000000000) (1826721/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (454341033/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (74401353/400000000) := imul_nn (454341033/2500000000) (74401353/400000000) hp17 hs17 (by norm_num)
  have hS17 : (2670000933/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3955543551/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2072918027/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1726894869/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (368557/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1507899/8388608) := rpow_mid 18 (by norm_num) rp94 rp95 h1 h2
  have hx18r : (2051080058696398331/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16041563256328683/400000000000000) := imul_nn (2051080058696398331/51200000000000000) (16041563256328683/400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (618875/262144) (630405/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (305/128) (5765/262144) (by norm_num) hx18
  have hc18r : (-3704034839/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7103692497/10000000000) := cos_encl2 _ (305/128) (isub (-3704034839/5000000000) (-7103692497/10000000000) (imul_py (-226773703/312500000) (-7255003679/10000000000) pt93.1 hd18.1 (by norm_num)) (imul_px (-75655591/5000000000) (75655591/5000000000) pt93.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6719114971/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3519978057/5000000000) := sin_encl2 _ (305/128) (iadd (6719114971/10000000000) (3519978057/5000000000) (imul_nn (6878703643/10000000000) (3440183721/5000000000) pt93.2 hd18.1 (by norm_num)) (imul_nx (-2493573/156250000) (2493573/156250000) pt93.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-3704034839/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7103692497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6719114971/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3519978057/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1331641777/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-3121037/25000000) := imul_px (-1331641777/10000000000) (-3121037/25000000) hp18 hc18 (by norm_num)
  have hi18 : (590414251/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (632735657/5000000000) := imul_nn (590414251/5000000000) (632735657/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (334589789/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2707128751/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3253746529/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1179815263/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2854101/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2920521/16777216) := rpow_mid 19 (by norm_num) rp97 rp98 h1 h2
  have hx19r : (16715580084722537823/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (40854090835946787/1000000000000000) := imul_nn (16715580084722537823/409600000000000000) (40854090835946787/1000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (407687/131072) (413561/131072) hx19r (by norm_num)
  have hd19 := dtrig _ (401/128) (2937/131072) (by norm_num) hx19
  have hc19r : (-5000790969/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2498784191/2500000000) := cos_encl2 _ (401/128) (isub (-5000790969/5000000000) (-2498784191/2500000000) (imul_py (-9999614547/10000000000) (-1999420831/2000000000) pt96.1 hd19.1 (by norm_num)) (imul_px (-1967391/10000000000) (1967391/10000000000) pt96.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-136288317/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (311867089/10000000000) := sin_encl2 _ (401/128) (iadd (-136288317/10000000000) (311867089/10000000000) (imul_nn (21944591/2500000000) (10975051/1250000000) pt96.2 hd19.1 (by norm_num)) (imul_nx (-224066681/10000000000) (224066681/10000000000) pt96.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-5000790969/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2498784191/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-136288317/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (311867089/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1741041547/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-664199/3906250) := imul_px (-1741041547/10000000000) (-664199/3906250) hp19 hc19 (by norm_num)
  have hi19 : (-2372461/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (424131/78125000) := imul_px (-2372461/1000000000) (424131/78125000) hp19 hs19 (by norm_num)
  have hS19 : (-402682391/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (1006779311/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3230021919/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (238677491/500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-6390689/156250000) (81794861/5000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (2797978887/625000000) (66233003753/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-33079789393/10000000000) (-12619781/3906250) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (11278868703/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (6817990823/2000000000) := iadd (11278868703/10000000000) (6817990823/2000000000) (iadd (2772416131/625000000) (2655863739/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-21825071/39062500) (13969062941/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-387850923/2000000000) (-643480929/5000000000) hM hI19 (by norm_num)
  have f3 := icmul (-45076759/1000000000) (8058489/78125000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-533174291/1000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (8179542573/5000000000) := isub (-533174291/1000000000) (8179542573/5000000000) (isub (-2150128159/5000000000) (3977079389/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (77/128) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (33874149/500000000) (707298129/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-82294741/2500000000) (47078541/625000000) hT hi19 (by norm_num)
  have hY := iadd (21769001/625000000) (292110957/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4831390293/2000000000) (-1472913173/625000000) hT hr19 (by norm_num)
  have v2 := imul_nx (-5513703/2500000000) (9638123/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-6041647397/2500000000) (-5886138989/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2443847657/10000000000) (-73928833/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1927600097657/10000000000) (-384664764881/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6496810913/2500000000) (1443/512) hT h2s (by norm_num)
  have g1 := imul_nx (40879032347/1250000000) (335603185603/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-33432239/5000000000) (153005259/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (163482697149/5000000000) (167878095431/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4906880767/10000000000) (-4418739519/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (-209294069/200000000) (571644507/1250000000) hw hi19 (by norm_num)
  have hZI := isub (-9480036823/10000000000) (6045963931/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1497831257/1250000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (1769420849/500000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6398955959/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (14234448663/5000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1497831257/1250000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6398955959/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (19/32) (77/128) (111/8) (2920521/16777216) (1497831257/1250000000) (6398955959/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (77/128) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (28385/2048) ≤ t) (h4 : t ≤ (111/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28385/2048) ≤ t ∧ t ≤ (111/8) := ⟨h3, h4⟩
  have hM : (-51/128) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1382107/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1967498272016761239/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (38469668521126287/4000000000000000) := imul_nn (1967498272016761239/204800000000000000) (38469668521126287/4000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3485193/1048576) (3496439/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3409/1024) (5623/1048576) (by norm_num) hx2
  have hc2r : (-2458678223/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4907289447/5000000000) := cos_encl2 _ (3409/1024) (isub (-2458678223/2500000000) (-4907289447/5000000000) (imul_py (-392988661/400000000) (-9824575261/10000000000) pt45.1 hd2.1 (by norm_num)) (imul_nx (-9996367/10000000000) (9996367/10000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-479201411/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-56606517/312500000) := sin_encl2 _ (3409/1024) (iadd (-479201411/2500000000) (-56606517/312500000) (imul_py (-116507531/625000000) (-466023423/2500000000) pt45.2 hd2.1 (by norm_num)) (imul_nx (-13171287/2500000000) (13171287/2500000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2458678223/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4907289447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-479201411/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-56606517/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6481468931/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1286652907/2000000000) := imul_px (-6481468931/10000000000) (-1286652907/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1263251543/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1187342877/10000000000) := imul_px (-1263251543/10000000000) (-1187342877/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3518531069/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (713347093/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1263251543/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1187342877/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8663667/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3118410981381784753/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (121945964042258889/8000000000000000) := imul_nn (3118410981381784753/204800000000000000) (121945964042258889/8000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1394625/524288) (1403455/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5465/2048) (4415/524288) (by norm_num) hx3
  have hc3r : (-2234952701/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-553921883/625000000) := cos_encl2 _ (5465/2048) (isub (-2234952701/2500000000) (-553921883/625000000) (imul_py (-139084973/156250000) (-445056133/500000000) pt48.1 hd3.1 (by norm_num)) (imul_px (-9593133/2500000000) (9593133/2500000000) pt48.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (179267067/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (185270211/400000000) := sin_encl2 _ (5465/2048) (iadd (179267067/400000000) (185270211/400000000) (imul_nn (4556635191/10000000000) (4556796759/10000000000) pt48.2 hd3.1 (by norm_num)) (imul_nx (-18739629/2500000000) (18739629/2500000000) pt48.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2234952701/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-553921883/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (179267067/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (185270211/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4616471759/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4537562407/10000000000) := imul_px (-4616471759/10000000000) (-4537562407/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (71704209/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (298976789/1250000000) := imul_nn (71704209/312500000) (298976789/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-109794069/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-485413471/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (206256629/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (240894287/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7286909/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (3934996544036162283/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7693933704220329/400000000000000) := imul_nn (3934996544036162283/204800000000000000) (7693933704220329/400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (95497/262144) (101111/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (3/8) (2807/262144) (by norm_num) hx4
  have hc4r : (4632661417/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9344296153/10000000000) := cos_encl2 _ (3/8) (isub (4632661417/5000000000) (9344296153/10000000000) (imul_nn (9304542767/10000000000) (465253811/500000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-39219933/10000000000) (39219933/10000000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3562877899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3762362701/10000000000) := sin_encl2 _ (3/8) (iadd (3562877899/10000000000) (3762362701/10000000000) (imul_nn (3662515309/10000000000) (3662725291/10000000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-9963741/1000000000) (9963741/1000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4632661417/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9344296153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3562877899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3762362701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (497611139/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2029270999/5000000000) := imul_nn (497611139/1250000000) (2029270999/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (382701771/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1634120621/10000000000) := imul_nn (382701771/2500000000) (1634120621/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1441474211/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (192982191/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2562090229/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (354824007/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3185781/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (9136779028883089059/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (17864760828028389/800000000000000) := imul_nn (9136779028883089059/409600000000000000) (17864760828028389/800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (885/256) (3565/1024) hx5r (by norm_num)
  have hd5 := dtrig _ (7105/2048) (25/2048) (by norm_num) hx5
  have hc5r : (-9507310421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9428036931/10000000000) := cos_encl2 _ (7105/2048) (isub (-9507310421/10000000000) (-9428036931/10000000000) (imul_py (-2367006597/2500000000) (-2366830241/2500000000) pt54.1 hd5.1 (by norm_num)) (imul_nx (-39284033/10000000000) (39284033/10000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3333724459/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3102331699/10000000000) := sin_encl2 _ (7105/2048) (iadd (-3333724459/10000000000) (-3102331699/10000000000) (imul_py (-643629593/2000000000) (-3217908193/10000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-57788247/5000000000) (57788247/5000000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9507310421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9428036931/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3333724459/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3102331699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-722127173/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3535788083/10000000000) := imul_px (-722127173/2000000000) (-3535788083/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-316516043/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-72716539/625000000) := imul_px (-316516043/2500000000) (-72716539/625000000) hp5 hs5 (by norm_num)
  have hS5 : (-727687443/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-448073027/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1296026057/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (209390929/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2854851/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (10171818506802365917/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (39777060216882579/1600000000000000) := imul_nn (10171818506802365917/409600000000000000) (39777060216882579/1600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6274661/1048576) (6303131/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12283/2048) (14235/1048576) (by norm_num) hx6
  have hc6r : (9555718123/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9633102913/10000000000) := cos_encl2 _ (12283/2048) (isub (9555718123/10000000000) (9633102913/10000000000) (imul_nn (1918793689/2000000000) (9594852591/10000000000) pt57.1 hd6.1 (by norm_num)) (imul_nx (-19125161/5000000000) (19125161/5000000000) pt57.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-184240233/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343536607/5000000000) := sin_encl2 _ (12283/2048) (iadd (-184240233/625000000) (-1343536607/5000000000) (imul_py (-2817588289/10000000000) (-2817328653/10000000000) pt57.2 hd6.1 (by norm_num)) (imul_px (-130255439/10000000000) (130255439/10000000000) pt57.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9555718123/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9633102913/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-184240233/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1343536607/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1603419687/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (409797929/1250000000) := imul_nn (1603419687/5000000000) (409797929/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-62701513/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-901765003/10000000000) := imul_px (-62701513/625000000) (-901765003/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2479151931/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (566062081/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (292801849/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (773362429/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2602021/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (11046931916181709583/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (53999006636309661/2000000000000000) := imul_nn (11046931916181709583/409600000000000000) (53999006636309661/2000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1926553/1048576) (1957479/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3793/2048) (15463/1048576) (by norm_num) hx7
  have hc7r : (-364660339/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2633636111/10000000000) := cos_encl2 _ (3793/2048) (isub (-364660339/1250000000) (-2633636111/10000000000) (imul_py (-2775610311/10000000000) (-86728391/312500000) pt60.1 hd7.1 (by norm_num)) (imul_px (-141672401/10000000000) (141672401/10000000000) pt60.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9565104469/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4824005533/5000000000) := sin_encl2 _ (3793/2048) (iadd (9565104469/10000000000) (4824005533/5000000000) (imul_nn (2401508867/2500000000) (9607080067/10000000000) pt60.2 hd7.1 (by norm_num)) (imul_nx (-40930999/10000000000) (40930999/10000000000) pt60.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-364660339/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2633636111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9565104469/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4824005533/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-904897557/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-50286799/625000000) := imul_px (-904897557/10000000000) (-50286799/625000000) hp7 hc7 (by norm_num)
  have hi7 : (2922186457/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (598533807/2000000000) := imul_nn (2922186457/10000000000) (598533807/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (787127187/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2025721621/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1607494153/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (470753933/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1200591/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (11804989632111120977/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (230818011126560697/8000000000000000) := imul_nn (11804989632111120977/409600000000000000) (230818011126560697/8000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3866845/1048576) (3900195/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7585/2048) (16675/1048576) (by norm_num) hx8
  have hc8r : (-854654459/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2093996627/2500000000) := cos_encl2 _ (7585/2048) (isub (-854654459/1000000000) (-2093996627/2500000000) (imul_py (-4230900263/5000000000) (-2115182643/2500000000) pt63.1 hd8.1 (by norm_num)) (imul_nx (-662063/78125000) (662063/78125000) pt63.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5463534941/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-207749329/400000000) := sin_encl2 _ (7585/2048) (iadd (-5463534941/10000000000) (-207749329/400000000) (imul_py (-1065794199/2000000000) (-5328297171/10000000000) pt63.2 hd8.1 (by norm_num)) (imul_nx (-67281973/5000000000) (67281973/5000000000) pt63.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-854654459/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2093996627/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5463534941/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-207749329/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-97855611/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-471786281/2000000000) := imul_px (-97855611/400000000) (-471786281/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1563899727/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-146271253/1000000000) := imul_px (-1563899727/10000000000) (-146271253/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-872135901/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-41651223/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1651088579/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1151659467/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4473873/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3118410981383101817/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (243891928084419321/8000000000000000) := imul_nn (3118410981383101817/102400000000000000) (243891928084419321/8000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1394625/262144) (1403455/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5465/1024) (4415/262144) (by norm_num) hx9
  have hc9r : (2854831553/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5983748949/10000000000) := cos_encl2 _ (5465/1024) (isub (2854831553/5000000000) (5983748949/10000000000) (imul_nn (2923145697/5000000000) (5847120661/10000000000) pt66.1 hd9.1 (by norm_num)) (imul_nx (-2134817/156250000) (2134817/156250000) pt66.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4105442783/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8012781917/10000000000) := sin_encl2 _ (5465/1024) (iadd (-4105442783/5000000000) (-8012781917/10000000000) (imul_py (-2028102253/2500000000) (-8111258471/10000000000) pt66.2 hd9.1 (by norm_num)) (imul_px (-49238277/5000000000) (49238277/5000000000) pt66.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2854831553/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5983748949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4105442783/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8012781917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (93540303/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (797824051/5000000000) := imul_nn (93540303/625000000) (797824051/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-437908879/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2100349627/10000000000) := imul_px (-437908879/2000000000) (-2100349627/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (624508947/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (631219159/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-67306977/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (202969307/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2099557/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1307177557292188547/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (127793472661219059/4000000000000000) := imul_nn (1307177557292188547/40960000000000000) (127793472661219059/4000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (521755/1048576) (558565/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1055/2048) (18405/1048576) (by norm_num) hx10
  have hc10r : (8614440781/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8788726207/10000000000) := cos_encl2 _ (1055/2048) (isub (8614440781/10000000000) (8788726207/10000000000) (imul_nn (8700913233/10000000000) (1740450751/2000000000) pt69.1 hd10.1 (by norm_num)) (imul_px (-21618113/2500000000) (21618113/2500000000) pt69.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4773034169/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5079283527/10000000000) := sin_encl2 _ (1055/2048) (iadd (4773034169/10000000000) (5079283527/10000000000) (imul_nn (2462889699/5000000000) (2463269149/5000000000) pt69.2 hd10.1 (by norm_num)) (imul_px (-152745229/10000000000) (152745229/10000000000) pt69.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8614440781/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8788726207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4773034169/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5079283527/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (52940967/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (439940253/2000000000) := imul_nn (52940967/250000000) (439940253/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (46933107/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (79454819/625000000) := imul_nn (46933107/400000000) (79454819/625000000) hp10 hs10 (by norm_num)
  have hS10 : (2742147627/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3462139583/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (634871859/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1474246411/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1982565/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (6806425731835516409/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (266166375280718193/8000000000000000) := imul_nn (6806425731835516409/204800000000000000) (266166375280718193/8000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1906909/1048576) (1945379/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1881/1024) (19235/1048576) (by norm_num) hx11
  have hc11r : (-561372053/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2452453711/10000000000) := cos_encl2 _ (1881/1024) (isub (-561372053/2000000000) (-2452453711/10000000000) (imul_py (-2629878227/10000000000) (-2629435749/10000000000) pt72.1 hd11.1 (by norm_num)) (imul_px (-88491019/5000000000) (88491019/5000000000) pt72.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9598125963/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9696233819/10000000000) := sin_encl2 _ (1881/1024) (iadd (9598125963/10000000000) (9696233819/10000000000) (imul_nn (4823184127/5000000000) (1205998941/1250000000) pt72.2 hd11.1 (by norm_num)) (imul_nx (-48242291/10000000000) (48242291/10000000000) pt72.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-561372053/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2452453711/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9598125963/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9696233819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-663373819/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-142213843/2500000000) := imul_px (-663373819/10000000000) (-142213843/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1113159749/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2291609503/10000000000) := imul_nn (1113159749/5000000000) (2291609503/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (129923363/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2893284211/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2861191357/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1882927957/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1881461/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (14106815050841156651/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (275824638126567123/8000000000000000) := imul_nn (14106815050841156651/409600000000000000) (275824638126567123/8000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (24777/8192) (25087/8192) hx12r (by norm_num)
  have hd12 := dtrig _ (6233/2048) (155/8192) (by norm_num) hx12
  have hc12r : (-623151499/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9931565887/10000000000) := cos_encl2 _ (6233/2048) (isub (-623151499/625000000) (-9931565887/10000000000) (imul_py (-9951885631/10000000000) (-124376303/125000000) pt75.1 hd12.1 (by norm_num)) (imul_px (-18538353/10000000000) (18538353/10000000000) pt75.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (395653903/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (46723217/400000000) := sin_encl2 _ (6233/2048) (iadd (395653903/5000000000) (46723217/400000000) (imul_nn (122450803/1250000000) (979781807/10000000000) pt75.2 hd12.1 (by norm_num)) (imul_nx (-94149309/5000000000) (94149309/5000000000) pt75.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-623151499/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9931565887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (395653903/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (46723217/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2236242757/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-273087241/1250000000) := imul_px (-2236242757/10000000000) (-273087241/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (174068071/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (26198599/1000000000) := imul_nn (174068071/10000000000) (26198599/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-157468949/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (708586283/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (758814857/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (251740119/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (896507/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (14561217502303820523/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (28470937867832973/800000000000000) := imul_nn (14561217502303820523/409600000000000000) (28470937867832973/800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (541837/131072) (546931/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4253/1024) (2547/131072) (by norm_num) hx13
  have hc13r : (-683588021/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5138232263/10000000000) := cos_encl2 _ (4253/1024) (isub (-683588021/1250000000) (-5138232263/10000000000) (imul_py (-2651984459/5000000000) (-5302967513/10000000000) pt78.1 hd13.1 (by norm_num)) (imul_nx (-658941/40000000) (658941/40000000) pt78.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2145140407/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8372826883/10000000000) := sin_encl2 _ (4253/1024) (iadd (-2145140407/2500000000) (-8372826883/10000000000) (imul_py (-8477494543/10000000000) (-529743373/625000000) pt78.2 hd13.1 (by norm_num)) (imul_nx (-20613417/2000000000) (20613417/2000000000) pt78.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-683588021/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5138232263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2145140407/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8372826883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-233780459/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-53823783/500000000) := imul_px (-233780459/2000000000) (-53823783/500000000) hp13 hc13 (by norm_num)
  have hi13 : (-917021461/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-877066653/5000000000) := imul_px (-917021461/5000000000) (-877066653/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-331592811/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-367889377/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (600608253/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1136854299/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (428709/2097152) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (187274105752756183/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (36616920448424109/1000000000000000) := imul_nn (187274105752756183/5120000000000000) (36616920448424109/1000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2705873/524288) (2726959/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10611/2048) (10543/524288) (by norm_num) hx14
  have hc14r : (2168760473/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2348616731/5000000000) := cos_encl2 _ (10611/2048) (isub (2168760473/5000000000) (2348616731/5000000000) (imul_nn (2258460237/5000000000) (2258916967/5000000000) pt81.1 hd14.1 (by norm_num)) (imul_nx (-22424941/1250000000) (22424941/1250000000) pt81.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9012126543/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8828622911/10000000000) := sin_encl2 _ (10611/2048) (iadd (-9012126543/10000000000) (-8828622911/10000000000) (imul_py (-4460638311/5000000000) (-139366763/156250000) pt81.2 hd14.1 (by norm_num)) (imul_px (-90849921/10000000000) (90849921/10000000000) pt81.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2168760473/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2348616731/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9012126543/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8828622911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (868599297/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (192045809/2000000000) := imul_nn (868599297/10000000000) (192045809/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1842298393/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-883976787/5000000000) := imul_px (-1842298393/10000000000) (-883976787/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-457771947/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (148084917/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-641081887/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (31609689/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1645121/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (15373600991651915467/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1174193641884549/31250000000000) := imul_nn (15373600991651915467/409600000000000000) (1174193641884549/31250000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6414259/1048576) (6457421/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6285/1024) (21581/1048576) (by norm_num) hx15
  have hc15r : (394496647/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9924187993/10000000000) := cos_encl2 _ (6285/1024) (isub (394496647/400000000) (9924187993/10000000000) (imul_nn (4946127151/5000000000) (4947174933/5000000000) pt84.1 hd15.1 (by norm_num)) (imul_nx (-29838127/10000000000) (29838127/10000000000) pt84.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1653410693/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1245827553/10000000000) := sin_encl2 _ (6285/1024) (iadd (-1653410693/10000000000) (-1245827553/10000000000) (imul_py (-28995453/200000000) (-362366399/2500000000) pt84.2 hd15.1 (by norm_num)) (imul_px (-203638043/10000000000) (203638043/10000000000) pt84.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394496647/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9924187993/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1653410693/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1245827553/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1893661811/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1946269283/10000000000) := imul_nn (1893661811/10000000000) (1946269283/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-162128249/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-239208731/10000000000) := imul_px (-162128249/5000000000) (-239208731/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (179486233/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2538608951/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-193067677/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (266546293/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1582475/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (7869993088074953017/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (76939337042178759/2000000000000000) := imul_nn (7869993088074953017/204800000000000000) (76939337042178759/2000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (190961/262144) (201999/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1535/2048) (5519/262144) (by norm_num) hx16
  have hc16r : (14350323/20000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7463648447/10000000000) := cos_encl2 _ (1535/2048) (isub (14350323/20000000) (7463648447/10000000000) (imul_nn (914824227/1250000000) (7320216131/10000000000) pt87.1 hd16.1 (by norm_num)) (imul_px (-35858079/2500000000) (35858079/2500000000) pt87.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3328594707/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (69669289/100000000) := sin_encl2 _ (1535/2048) (iadd (3328594707/5000000000) (69669289/100000000) (imul_nn (272452169/400000000) (6812814089/10000000000) pt87.2 hd16.1 (by norm_num)) (imul_px (-154114811/10000000000) (154114811/10000000000) pt87.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (14350323/20000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (7463648447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3328594707/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (69669289/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (66227851/500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1407985339/10000000000) := imul_nn (66227851/500000000) (1407985339/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (122893777/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (657140661/5000000000) := imul_nn (122893777/1000000000) (657140661/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (690111721/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (394659429/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (52719877/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (316165523/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3051605/16777216) := rpow_mid 17 (by norm_num) rp99 rp100 h1 h2
  have hx17r : (4021038038550450463/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (314486681190339321/8000000000000000) := imul_nn (4021038038550450463/102400000000000000) (314486681190339321/8000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1645041/1048576) (1690127/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3257/2048) (22543/1048576) (by norm_num) hx17
  have hc17r : (-205145199/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3929261/2000000000) := cos_encl2 _ (3257/2048) (isub (-205145199/5000000000) (3929261/2000000000) (imul_py (-195344619/10000000000) (-97649737/5000000000) pt90.1 hd17.1 (by norm_num)) (imul_px (-214945779/10000000000) (214945779/10000000000) pt90.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9991581663/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5001145747/5000000000) := sin_encl2 _ (3257/2048) (iadd (9991581663/10000000000) (5001145747/5000000000) (imul_nn (1999156263/2000000000) (4999045921/5000000000) pt90.2 hd17.1 (by norm_num)) (imul_nx (-1049913/2500000000) (1049913/2500000000) pt90.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-205145199/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (3929261/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9991581663/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (5001145747/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-18656913/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (446683/1250000000) := imul_px (-18656913/2500000000) (446683/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (888789683/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (22741439/125000000) := imul_nn (888789683/5000000000) (22741439/125000000) hp17 hs17 (by norm_num)
  have hS17 : (83931851/312500000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1975083877/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2041178751/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (680028547/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-314778993/2000000000) (-1049148137/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (28290458421/10000000000) (47176980449/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-317167521/2500000000) (7593611/1250000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (6361973343/2500000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (115471453/25000000) := iadd (6361973343/2500000000) (115471453/25000000) (iadd (26090394/9765625) (5765979039/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (37225087353/10000000000) (54808577587/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1354744371/10000000000) (-797335449/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (15109424611/5000000000) (386604463/125000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (3547032881/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (810764773/312500000) := isub (3547032881/5000000000) (810764773/312500000) (isub (19011211401/5000000000) (28081660979/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (77/128) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (13/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-1423803/10000000000) (3716807/1250000000) hM hr17 (by norm_num)
  have u2 := imul_nn (3079625873/1250000000) (2524299729/1000000000) hT hi17 (by norm_num)
  have hY := iadd (24635583181/10000000000) (12636365873/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-64716167/625000000) (49581813/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-724883369/10000000000) (-694366939/10000000000) hM hi17 (by norm_num)
  have hYI := isub (-341091733/10000000000) (387232591/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-606994629/2500000000) (-469970703/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-481896057129/2500000000) (-30051686801/156250000) hm hsq (by norm_num)
  have hwi := imul_nn (2815284729/1000000000) (777/256) hT h2s (by norm_num)
  have g1 := imul_nx (-137763057/2000000000) (14385108501/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (5004392043/10000000000) (2760952829/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (2157788379/5000000000) (19907014159/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-45301317/2000000000) (5423011/5000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-175344156601/5000000000) (-170941626787/5000000000) hw hi17 (by norm_num)
  have hZI := isub (341656746989/10000000000) (43837394903/1250000000) g3 g4 (by norm_num)
  have hPR2 : (12832682287/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (33968373013/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4190810573/5000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (27834132129/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12832682287/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4190810573/5000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (77/128) (39/64) (111/8) (3051605/16777216) (12832682287/10000000000) (4190810573/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (79/128)) (h3 : (14177/1024) ≤ t) (h4 : t ≤ (28385/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14177/1024) ≤ t ∧ t ≤ (28385/2048) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-49/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp101 rp102 h1 h2
  have hx2r : (4913373789392570739/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1967498272021927309/204800000000000000) := imul_nn (4913373789392570739/512000000000000000) (1967498272021927309/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (868477/262144) (871299/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1699/512) (1411/262144) (by norm_num) hx2
  have hc2r : (-9853639081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-196691327/200000000) := cos_encl2 _ (1699/512) (isub (-9853639081/10000000000) (-196691327/200000000) (imul_py (-9844174017/10000000000) (-4922015707/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1183133/1250000000) (1183133/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-362292533/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170546391/1000000000) := sin_encl2 _ (1699/512) (iadd (-362292533/2000000000) (-170546391/1000000000) (imul_py (-70339041/400000000) (-35169011/200000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-662333/125000000) (662333/125000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9853639081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-196691327/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-362292533/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-170546391/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6458870661/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6411551759/10000000000) := imul_px (-6458870661/10000000000) (-6411551759/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1187378893/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-555930467/5000000000) := imul_px (-1187378893/10000000000) (-555930467/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3541129339/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3588448241/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1187378893/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-555930467/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp103 rp104 h1 h2
  have hx3r : (7787513208217291253/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6236821962773907323/409600000000000000) := imul_nn (7787513208217291253/512000000000000000) (6236821962773907323/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2771871/1048576) (2789473/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5431/2048) (8801/1048576) (by norm_num) hx3
  have hc3r : (-4432023339/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8784772803/10000000000) := cos_encl2 _ (5431/2048) (isub (-4432023339/5000000000) (-8784772803/10000000000) (imul_py (-4412282579/5000000000) (-8824254323/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-493519/125000000) (493519/125000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (462970701/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778006929/10000000000) := sin_encl2 _ (5431/2048) (iadd (462970701/1000000000) (4778006929/10000000000) (imul_nn (1175943531/2500000000) (940787963/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-37033557/5000000000) (37033557/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4432023339/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8784772803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (462970701/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4778006929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4538228859/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4459202071/10000000000) := imul_px (-4538228859/10000000000) (-4459202071/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (470013273/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (152890729/625000000) := imul_nn (470013273/2000000000) (152890729/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-194746/1953125) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-87075383/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (72667967/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (133439073/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp105 rp106 h1 h2
  have hx4r : (9826747578791733783/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (393499654404133403/20480000000000000) := imul_nn (9826747578791733783/512000000000000000) (393499654404133403/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (22499/65536) (23901/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (725/2048) (701/65536) (by norm_num) hx4
  have hc4r : (9342306193/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (294281323/312500000) := cos_encl2 _ (725/2048) (isub (9342306193/10000000000) (294281323/312500000) (imul_nn (9379385967/10000000000) (4689961281/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-18539887/5000000000) (18539887/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3366032271/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3566893601/10000000000) := sin_encl2 _ (725/2048) (iadd (3366032271/10000000000) (3566893601/10000000000) (imul_nn (173318189/500000000) (866640523/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-100331509/10000000000) (100331509/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9342306193/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (294281323/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3366032271/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3566893601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (158829077/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1011515431/2500000000) := imul_nn (158829077/400000000) (1011515431/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (715326317/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1532533513/10000000000) := imul_nn (715326317/5000000000) (1532533513/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (594725481/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1587653947/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1296670053/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2866924243/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp107 rp108 h1 h2
  have hx5r : (22817001284565008559/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913677902889343823/40960000000000000) := imul_nn (22817001284565008559/1024000000000000000) (913677902889343823/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3599353/1048576) (3624967/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7055/2048) (12807/1048576) (by norm_num) hx5
  have hc5r : (-4790117973/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9506582403/10000000000) := cos_encl2 _ (7055/2048) (isub (-4790117973/5000000000) (-9506582403/10000000000) (imul_py (-9543765097/10000000000) (-2385763313/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-36470849/10000000000) (36470849/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-620524731/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2869271429/10000000000) := sin_encl2 _ (7055/2048) (iadd (-620524731/2000000000) (-2869271429/10000000000) (imul_py (-373257363/1250000000) (-149291809/500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-116564751/10000000000) (116564751/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4790117973/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9506582403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-620524731/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2869271429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-898217499/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3520697093/10000000000) := imul_px (-898217499/2500000000) (-3520697093/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-581787521/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-265653711/2500000000) := imul_px (-581787521/5000000000) (-265653711/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-619242591/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-345389199/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (178720633/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1804309399/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp109 rp110 h1 h2
  have hx6r : (25401773995232894417/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2034363701362544153/81920000000000000) := imul_nn (25401773995232894417/1024000000000000000) (2034363701362544153/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1561445/262144) (1568667/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12227/2048) (3611/262144) (by norm_num) hx6
  have hc6r : (2367729617/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778321483/5000000000) := cos_encl2 _ (12227/2048) (isub (2367729617/2500000000) (4778321483/5000000000) (imul_nn (594583087/625000000) (4757116021/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-10602731/2500000000) (10602731/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-50154983/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1473756077/5000000000) := sin_encl2 _ (12227/2048) (iadd (-50154983/156250000) (-1473756077/5000000000) (imul_py (-615772317/2000000000) (-3078569481/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-131057327/10000000000) (131057327/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2367729617/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4778321483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-50154983/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1473756077/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3134199707/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (641430519/2000000000) := imul_nn (3134199707/10000000000) (641430519/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-538614857/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-975416667/10000000000) := imul_px (-538614857/5000000000) (-975416667/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (628739279/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (715440849/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (7050707/200000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (207223183/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp111 rp112 h1 h2
  have hx7r : (27587168183143931083/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2761732979048017527/102400000000000000) := imul_nn (27587168183143931083/1024000000000000000) (2761732979048017527/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (473917/262144) (481731/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3733/2048) (3907/262144) (by norm_num) hx7
  have hc7r : (-527467307/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7338721/31250000) := cos_encl2 _ (3733/2048) (isub (-527467307/2000000000) (-7338721/31250000) (imul_py (-2493002071/10000000000) (-38948831/156250000) pt15.1 hd7.1 (by norm_num)) (imul_px (-1127613/78125000) (1127613/78125000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (602876949/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860709143/5000000000) := sin_encl2 _ (3733/2048) (iadd (602876949/625000000) (4860709143/5000000000) (imul_nn (9683186943/10000000000) (9684262527/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-37155759/10000000000) (37155759/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-527467307/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-7338721/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (602876949/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4860709143/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-805720069/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-44163773/625000000) := imul_px (-805720069/10000000000) (-44163773/625000000) hp7 hc7 (by norm_num)
  have hi7 : (2902448067/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (593988799/2000000000) := imul_nn (2902448067/10000000000) (593988799/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1709237047/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (538785757/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3254983417/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3798836727/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp113 rp114 h1 h2
  have hx8r : (29480242736381779477/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11804989632121487179/409600000000000000) := imul_nn (29480242736381779477/1024000000000000000) (11804989632121487179/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (59909/16384) (60427/16384) hx8r (by norm_num)
  have hd8 := dtrig _ (7521/2048) (259/16384) (by norm_num) hx8
  have hc8r : (-8704192693/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-427153723/500000000) := cos_encl2 _ (7521/2048) (isub (-8704192693/10000000000) (-427153723/500000000) (imul_py (-2156043091/2500000000) (-8623094789/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-80020329/10000000000) (80020329/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-81223637/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1231254157/2500000000) := sin_encl2 _ (7521/2048) (iadd (-81223637/156250000) (-1231254157/2500000000) (imul_py (-5061980941/10000000000) (-1012269691/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-136331827/10000000000) (136331827/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8704192693/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-427153723/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-81223637/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1231254157/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2451366799/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2367217417/10000000000) := imul_px (-2451366799/10000000000) (-2367217417/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-732001909/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-85292663/625000000) := imul_px (-732001909/5000000000) (-85292663/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-92766219/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-212074389/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1790979599/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2434154119/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (7787513208220580317/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12473643925542779147/409600000000000000) := imul_nn (7787513208220580317/256000000000000000) (12473643925542779147/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5543743/1048576) (5578945/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5431/1024) (17601/1048576) (by norm_num) hx9
  have hc9r : (5434449721/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (228557801/400000000) := cos_encl2 _ (5431/1024) (isub (5434449721/10000000000) (228557801/400000000) (imul_nn (2786902351/5000000000) (1393647511/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-139354981/10000000000) (139354981/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8395617639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4103651069/5000000000) := sin_encl2 _ (5431/1024) (iadd (-8395617639/10000000000) (-4103651069/5000000000) (imul_py (-8302044679/10000000000) (-4150437549/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-584831/62500000) (584831/62500000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5434449721/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (228557801/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8395617639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4103651069/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (350065061/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1497768949/10000000000) := imul_nn (350065061/2500000000) (1497768949/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2200702903/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1057361783/5000000000) := imul_px (-2200702903/10000000000) (-1057361783/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (164532623/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8035591/62500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-51215413/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (319430553/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp117 rp118 h1 h2
  have hx10r : (3264374886336332047/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6535887786466131513/204800000000000000) := imul_nn (3264374886336332047/102400000000000000) (6535887786466131513/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (242413/524288) (260883/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (983/2048) (9235/524288) (by norm_num) hx10
  have hc10r : (2196831741/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790275167/2000000000) := cos_encl2 _ (983/2048) (isub (2196831741/2500000000) (1790275167/2000000000) (imul_nn (8868663381/10000000000) (4435019709/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-81336417/10000000000) (81336417/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4460662059/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4773858623/10000000000) := sin_encl2 _ (983/2048) (iadd (4460662059/10000000000) (4773858623/10000000000) (imul_nn (577112771/1250000000) (2308809257/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-156240109/10000000000) (156240109/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2196831741/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1790275167/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4460662059/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4773858623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2121626871/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (440093633/2000000000) := imul_nn (2121626871/10000000000) (440093633/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1076989683/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (117353177/1000000000) := imul_nn (1076989683/10000000000) (117353177/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (2779757363/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (139446509/400000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (667266379/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1492962323/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp119 rp120 h1 h2
  have hx11r : (16997480641224610909/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13612851463681416051/409600000000000000) := imul_nn (16997480641224610909/512000000000000000) (13612851463681416051/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1868567/1048576) (1906921/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3687/2048) (19177/1048576) (by norm_num) hx11
  have hc11r : (-2452964957/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2096402437/10000000000) := cos_encl2 _ (3687/2048) (isub (-2452964957/10000000000) (-2096402437/10000000000) (imul_py (-2274873919/10000000000) (-90979739/400000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-89045519/5000000000) (89045519/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2423644363/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2444853637/2500000000) := sin_encl2 _ (3687/2048) (iadd (2423644363/2500000000) (2444853637/2500000000) (imul_nn (486809087/500000000) (486890513/500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-650067/156250000) (650067/156250000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2452964957/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2096402437/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2423644363/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2444853637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-568974689/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-477243237/10000000000) := imul_px (-568974689/10000000000) (-477243237/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (441391543/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2268372947/10000000000) := imul_nn (441391543/2000000000) (2268372947/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1105391337/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (47014367/156250000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1437112047/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (376133527/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp121 rp122 h1 h2
  have hx12r : (35228521574031192151/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14106815050851545561/409600000000000000) := imul_nn (35228521574031192151/1024000000000000000) (14106815050851545561/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3132015/1048576) (3171729/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1539/512) (19857/1048576) (by norm_num) hx12
  have hc12r : (-1986729767/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9880622039/10000000000) := cos_encl2 _ (1539/512) (isub (-1986729767/2000000000) (-9880622039/10000000000) (imul_py (-9908023727/10000000000) (-9906247147/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-6406277/2500000000) (6406277/2500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (291324209/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (19259977/125000000) := sin_encl2 _ (1539/512) (iadd (291324209/2500000000) (19259977/125000000) (imul_nn (1352926181/10000000000) (270633763/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-37525869/2000000000) (37525869/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1986729767/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9880622039/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (291324209/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (19259977/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2185159087/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2131703361/10000000000) := imul_px (-2185159087/10000000000) (-2131703361/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (10056319/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (169468901/5000000000) := imul_nn (10056319/400000000) (169468901/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (25623587/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (877216127/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3125632069/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (256267067/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp123 rp124 h1 h2
  have hx13r : (36363287040718912023/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1456121750231421511/40960000000000000) := imul_nn (36363287040718912023/1024000000000000000) (1456121750231421511/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4294015/1048576) (4335233/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8427/2048) (20609/1048576) (by norm_num) hx13
  have hc13r : (-1447357457/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5463393293/10000000000) := cos_encl2 _ (8427/2048) (isub (-1447357457/2500000000) (-5463393293/10000000000) (imul_py (-5626954971/10000000000) (-112517363/200000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-162474857/10000000000) (162474857/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2094309047/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4077226047/5000000000) := sin_encl2 _ (8427/2048) (iadd (-2094309047/2500000000) (-4077226047/5000000000) (imul_py (-8266642473/10000000000) (-8265045809/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-22118743/2000000000) (22118743/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1447357457/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5463393293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2094309047/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4077226047/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-151613163/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-560944901/5000000000) := imul_px (-151613163/1250000000) (-560944901/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1755059567/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1635244/9765625) := imul_px (-1755059567/10000000000) (-1635244/9765625) hp13 hs13 (by norm_num)
  have hS13 : (-1187281717/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-9786947/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (685286251/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (151611451/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp125 rp126 h1 h2
  have hx14r : (467673947024277683/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1872741057528861863/51200000000000000) := imul_nn (467673947024277683/12800000000000000) (1872741057528861863/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5369859/1048576) (5411837/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10529/2048) (20989/1048576) (by norm_num) hx14
  have hc14r : (198711259/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2169579973/5000000000) := cos_encl2 _ (10529/2048) (isub (198711259/500000000) (2169579973/5000000000) (imul_nn (2078138079/5000000000) (519638621/1250000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-91025489/5000000000) (91025489/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9178179597/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-563120913/625000000) := sin_encl2 _ (10529/2048) (iadd (-9178179597/10000000000) (-563120913/625000000) (imul_py (-9094968117/10000000000) (-1136643261/1250000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-2080287/250000000) (2080287/250000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (198711259/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2169579973/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9178179597/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-563120913/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (779608009/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (173785761/2000000000) := imul_nn (779608009/10000000000) (173785761/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1837955901/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1767443179/10000000000) := imul_px (-1837955901/10000000000) (-1767443179/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-101918427/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (62425513/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-467383399/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (658340037/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp127 rp128 h1 h2
  have hx15r : (38392027701012718967/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60053128873680943/1600000000000000) := imul_nn (38392027701012718967/1024000000000000000) (60053128873680943/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6371225/1048576) (6414439/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6243/1024) (21607/1048576) (by norm_num) hx15
  have hc15r : (9786286593/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4932395421/5000000000) := cos_encl2 _ (6243/1024) (isub (9786286593/10000000000) (4932395421/5000000000) (imul_nn (9824495603/10000000000) (1228322729/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-3820901/1000000000) (3820901/1000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-82269979/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1651381909/10000000000) := sin_encl2 _ (6243/1024) (iadd (-82269979/400000000) (-1651381909/10000000000) (imul_py (-1854262527/10000000000) (-1853868857/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-50621737/2500000000) (50621737/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9786286593/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4932395421/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-82269979/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1651381909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (459926799/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1894120707/10000000000) := imul_nn (459926799/2500000000) (1894120707/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-9872819/250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-155220223/5000000000) := imul_px (-9872819/250000000) (-155220223/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (89502093/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2518375837/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-862296159/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (347899591/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-491870281/5000000000) (-548200319/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-1493913359/1250000000) (4821840767/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (1379780397/500000000) (5682362121/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (7330280253/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (32685451053/10000000000) := iadd (7330280253/5000000000) (32685451053/10000000000) (iadd (-6467523717/5000000000) (4173477/9765625) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19826112069/10000000000) (4363043099/1250000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-67949139/5000000000) (168417219/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (-29618457/50000000) (-465660669/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (24145884321/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (4096393447/1000000000) := isub (24145884321/10000000000) (4096393447/1000000000) (isub (19489277631/10000000000) (3504024307/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (79/128) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-369945451/5000000000) (-70426291/1000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-2736718431/5000000000) (-268622693/625000000) hT hi15 (by norm_num)
  have hY := iadd (-1553331941/2500000000) (-2501112999/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (25470243083/10000000000) (13126127019/5000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (118840483/10000000000) (154262797/10000000000) hM hi15 (by norm_num)
  have hYI := isub (12657990143/5000000000) (5226682711/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-75340271/312500000) (-2332763671/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-961684495211/5000000000) (-959548649787/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6057067871/2000000000) (16242027283/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-91077325799/2500000000) (-70611542237/2000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-256567353/2000000000) (-37607177/400000000) hwi hi15 (by norm_num)
  have hZ := iadd (-365592139961/10000000000) (-35399789061/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2785807837/5000000000) (6152872041/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (59576542159/10000000000) (75956295651/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-70384679977/10000000000) (-26711835059/5000000000) g3 g4 (by norm_num)
  have hPR2 : (756530303/500000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (8456364997/2500000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10688151543/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (350114327/125000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (756530303/500000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10688151543/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (39/64) (79/128) (28385/2048) (3221363/16777216) (756530303/500000000) (10688151543/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (79/128) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (14177/1024) ≤ t) (h4 : t ≤ (28385/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14177/1024) ≤ t ∧ t ≤ (28385/2048) := ⟨h3, h4⟩
  have hM : (-49/128) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10937751/16777216) := rpow_mid 2 (by norm_num) rp129 rp130 h1 h2
  have hx2r : (4913373789392570739/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1967498272021927309/204800000000000000) := imul_nn (4913373789392570739/512000000000000000) (1967498272021927309/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (868477/262144) (871299/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1699/512) (1411/262144) (by norm_num) hx2
  have hc2r : (-9853639081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-196691327/200000000) := cos_encl2 _ (1699/512) (isub (-9853639081/10000000000) (-196691327/200000000) (imul_py (-9844174017/10000000000) (-4922015707/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1183133/1250000000) (1183133/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-362292533/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170546391/1000000000) := sin_encl2 _ (1699/512) (iadd (-362292533/2000000000) (-170546391/1000000000) (imul_py (-70339041/400000000) (-35169011/200000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-662333/125000000) (662333/125000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9853639081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-196691327/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-362292533/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-170546391/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6423988981/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6376925761/10000000000) := imul_px (-6423988981/10000000000) (-6376925761/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-73810397/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-552928129/5000000000) := imul_px (-73810397/625000000) (-552928129/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3576011019/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3623074239/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-73810397/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-552928129/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4258109/8388608) := rpow_mid 3 (by norm_num) rp131 rp132 h1 h2
  have hx3r : (7787513208217291253/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6236821962773907323/409600000000000000) := imul_nn (7787513208217291253/512000000000000000) (6236821962773907323/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2771871/1048576) (2789473/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5431/2048) (8801/1048576) (by norm_num) hx3
  have hc3r : (-4432023339/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8784772803/10000000000) := cos_encl2 _ (5431/2048) (isub (-4432023339/5000000000) (-8784772803/10000000000) (imul_py (-4412282579/5000000000) (-8824254323/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-493519/125000000) (493519/125000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (462970701/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778006929/10000000000) := sin_encl2 _ (5431/2048) (iadd (462970701/1000000000) (4778006929/10000000000) (imul_nn (1175943531/2500000000) (940787963/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-37033557/5000000000) (37033557/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4432023339/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8784772803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (462970701/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4778006929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4499444597/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4421092451/10000000000) := imul_px (-4499444597/10000000000) (-4421092451/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2329982023/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (75792053/312500000) := imul_nn (2329982023/10000000000) (75792053/312500000) hp3 hs3 (by norm_num)
  have hS3 : (-461716789/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-199504553/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1149015671/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (659744719/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7130765/16777216) := rpow_mid 4 (by norm_num) rp133 rp134 h1 h2
  have hx4r : (9826747578791733783/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (393499654404133403/20480000000000000) := imul_nn (9826747578791733783/512000000000000000) (393499654404133403/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (22499/65536) (23901/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (725/2048) (701/65536) (by norm_num) hx4
  have hc4r : (9342306193/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (294281323/312500000) := cos_encl2 _ (725/2048) (isub (9342306193/10000000000) (294281323/312500000) (imul_nn (9379385967/10000000000) (4689961281/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-18539887/5000000000) (18539887/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3366032271/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3566893601/10000000000) := sin_encl2 _ (725/2048) (iadd (3366032271/10000000000) (3566893601/10000000000) (imul_nn (173318189/500000000) (866640523/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-100331509/10000000000) (100331509/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9342306193/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (294281323/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3366032271/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3566893601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3927954559/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4002477567/10000000000) := imul_nn (3927954559/10000000000) (4002477567/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (707620877/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (151602507/1000000000) := imul_nn (707620877/5000000000) (151602507/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (3004520981/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (640891871/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (102570297/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (708878627/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6213331/16777216) := rpow_mid 5 (by norm_num) rp135 rp136 h1 h2
  have hx5r : (22817001284565008559/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913677902889343823/40960000000000000) := imul_nn (22817001284565008559/1024000000000000000) (913677902889343823/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3599353/1048576) (3624967/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7055/2048) (12807/1048576) (by norm_num) hx5
  have hc5r : (-4790117973/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9506582403/10000000000) := cos_encl2 _ (7055/2048) (isub (-4790117973/5000000000) (-9506582403/10000000000) (imul_py (-9543765097/10000000000) (-2385763313/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-36470849/10000000000) (36470849/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-620524731/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2869271429/10000000000) := sin_encl2 _ (7055/2048) (iadd (-620524731/2000000000) (-2869271429/10000000000) (imul_py (-373257363/1250000000) (-149291809/500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-116564751/10000000000) (116564751/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4790117973/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9506582403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-620524731/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2869271429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-354797703/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3476706271/10000000000) := imul_px (-354797703/1000000000) (-3476706271/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-574518077/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-524668779/5000000000) := imul_px (-574518077/5000000000) (-524668779/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-543456049/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-68061729/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1415221271/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (35723539/200000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5552069/16777216) := rpow_mid 6 (by norm_num) rp137 rp138 h1 h2
  have hx6r : (25401773995232894417/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2034363701362544153/81920000000000000) := imul_nn (25401773995232894417/1024000000000000000) (2034363701362544153/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1561445/262144) (1568667/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12227/2048) (3611/262144) (by norm_num) hx6
  have hc6r : (2367729617/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778321483/5000000000) := cos_encl2 _ (12227/2048) (isub (2367729617/2500000000) (4778321483/5000000000) (imul_nn (594583087/625000000) (4757116021/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-10602731/2500000000) (10602731/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-50154983/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1473756077/5000000000) := sin_encl2 _ (12227/2048) (iadd (-50154983/156250000) (-1473756077/5000000000) (imul_py (-615772317/2000000000) (-3078569481/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-131057327/10000000000) (131057327/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2367729617/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4778321483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-50154983/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1473756077/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1545316231/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3162571261/10000000000) := imul_nn (1545316231/5000000000) (3162571261/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1062255579/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-480928897/5000000000) := imul_px (-1062255579/10000000000) (-480928897/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2547176413/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (578064869/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (88241423/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (206079789/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5048195/16777216) := rpow_mid 7 (by norm_num) rp139 rp140 h1 h2
  have hx7r : (27587168183143931083/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2761732979048017527/102400000000000000) := imul_nn (27587168183143931083/1024000000000000000) (2761732979048017527/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (473917/262144) (481731/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3733/2048) (3907/262144) (by norm_num) hx7
  have hc7r : (-527467307/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7338721/31250000) := cos_encl2 _ (3733/2048) (isub (-527467307/2000000000) (-7338721/31250000) (imul_py (-2493002071/10000000000) (-38948831/156250000) pt15.1 hd7.1 (by norm_num)) (imul_px (-1127613/78125000) (1127613/78125000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (602876949/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860709143/5000000000) := sin_encl2 _ (3733/2048) (iadd (602876949/625000000) (4860709143/5000000000) (imul_nn (9683186943/10000000000) (9684262527/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-37155759/10000000000) (37155759/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-527467307/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-7338721/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (602876949/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4860709143/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-793563671/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-43497457/625000000) := imul_px (-793563671/10000000000) (-43497457/625000000) hp7 hc7 (by norm_num)
  have hi7 : (714664427/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2925134611/10000000000) := imul_nn (714664427/2500000000) (2925134611/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (876806371/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2194365033/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (16058117/50000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3749453767/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4648837/16777216) := rpow_mid 8 (by norm_num) rp141 rp142 h1 h2
  have hx8r : (29480242736381779477/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11804989632121487179/409600000000000000) := imul_nn (29480242736381779477/1024000000000000000) (11804989632121487179/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (59909/16384) (60427/16384) hx8r (by norm_num)
  have hd8 := dtrig _ (7521/2048) (259/16384) (by norm_num) hx8
  have hc8r : (-8704192693/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-427153723/500000000) := cos_encl2 _ (7521/2048) (isub (-8704192693/10000000000) (-427153723/500000000) (imul_py (-2156043091/2500000000) (-8623094789/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-80020329/10000000000) (80020329/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-81223637/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1231254157/2500000000) := sin_encl2 _ (7521/2048) (iadd (-81223637/156250000) (-1231254157/2500000000) (imul_py (-5061980941/10000000000) (-1012269691/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-136331827/10000000000) (136331827/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8704192693/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-427153723/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-81223637/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1231254157/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1205932291/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-232907069/1000000000) := imul_px (-1205932291/5000000000) (-232907069/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1440412327/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-671345657/5000000000) := imul_px (-1440412327/10000000000) (-671345657/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-2057037/31250000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-134705657/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1771211073/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2406762453/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1080721/4194304) := rpow_mid 9 (by norm_num) rp143 rp144 h1 h2
  have hx9r : (7787513208220580317/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12473643925542779147/409600000000000000) := imul_nn (7787513208220580317/256000000000000000) (12473643925542779147/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5543743/1048576) (5578945/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5431/1024) (17601/1048576) (by norm_num) hx9
  have hc9r : (5434449721/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (228557801/400000000) := cos_encl2 _ (5431/1024) (isub (5434449721/10000000000) (228557801/400000000) (imul_nn (2786902351/5000000000) (1393647511/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-139354981/10000000000) (139354981/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8395617639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4103651069/5000000000) := sin_encl2 _ (5431/1024) (iadd (-8395617639/10000000000) (-4103651069/5000000000) (imul_py (-8302044679/10000000000) (-4150437549/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-584831/62500000) (584831/62500000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5434449721/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (228557801/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8395617639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4103651069/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (344107229/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1472277733/10000000000) := imul_nn (344107229/2500000000) (1472277733/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-540812033/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-415746527/2000000000) := imul_px (-540812033/2500000000) (-415746527/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (179544269/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (334393019/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-392037059/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (164014909/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1012681/4194304) := rpow_mid 10 (by norm_num) rp145 rp146 h1 h2
  have hx10r : (3264374886336332047/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6535887786466131513/204800000000000000) := imul_nn (3264374886336332047/102400000000000000) (6535887786466131513/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (242413/524288) (260883/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (983/2048) (9235/524288) (by norm_num) hx10
  have hc10r : (2196831741/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790275167/2000000000) := cos_encl2 _ (983/2048) (isub (2196831741/2500000000) (1790275167/2000000000) (imul_nn (8868663381/10000000000) (4435019709/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-81336417/10000000000) (81336417/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4460662059/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4773858623/10000000000) := sin_encl2 _ (983/2048) (iadd (4460662059/10000000000) (4773858623/10000000000) (imul_nn (577112771/1250000000) (2308809257/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-156240109/10000000000) (156240109/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2196831741/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1790275167/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4460662059/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4773858623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1041901049/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (540309443/2500000000) := imul_nn (1041901049/5000000000) (540309443/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1057788903/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (72038113/625000000) := imul_nn (1057788903/10000000000) (72038113/625000000) hp10 hs10 (by norm_num)
  have hS10 : (1400989587/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (437351231/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (166437961/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (740319813/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (954829/4194304) := rpow_mid 11 (by norm_num) rp147 rp148 h1 h2
  have hx11r : (16997480641224610909/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13612851463681416051/409600000000000000) := imul_nn (16997480641224610909/512000000000000000) (13612851463681416051/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1868567/1048576) (1906921/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3687/2048) (19177/1048576) (by norm_num) hx11
  have hc11r : (-2452964957/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2096402437/10000000000) := cos_encl2 _ (3687/2048) (isub (-2452964957/10000000000) (-2096402437/10000000000) (imul_py (-2274873919/10000000000) (-90979739/400000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-89045519/5000000000) (89045519/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2423644363/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2444853637/2500000000) := sin_encl2 _ (3687/2048) (iadd (2423644363/2500000000) (2444853637/2500000000) (imul_nn (486809087/500000000) (486890513/500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-650067/156250000) (650067/156250000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2452964957/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2096402437/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2423644363/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2444853637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-111682991/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-468386029/10000000000) := imul_px (-111682991/2000000000) (-468386029/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (270749819/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2226273683/10000000000) := imul_nn (270749819/1250000000) (2226273683/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2243564219/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3030423819/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (707937599/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3706913309/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (904905/4194304) := rpow_mid 12 (by norm_num) rp149 rp150 h1 h2
  have hx12r : (35228521574031192151/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14106815050851545561/409600000000000000) := imul_nn (35228521574031192151/1024000000000000000) (14106815050851545561/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3132015/1048576) (3171729/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1539/512) (19857/1048576) (by norm_num) hx12
  have hc12r : (-1986729767/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9880622039/10000000000) := cos_encl2 _ (1539/512) (isub (-1986729767/2000000000) (-9880622039/10000000000) (imul_py (-9908023727/10000000000) (-9906247147/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-6406277/2500000000) (6406277/2500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (291324209/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (19259977/125000000) := sin_encl2 _ (1539/512) (iadd (291324209/2500000000) (19259977/125000000) (imul_nn (1352926181/10000000000) (270633763/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-37525869/2000000000) (37525869/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1986729767/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9880622039/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (291324209/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (19259977/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1071573317/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1045359533/5000000000) := imul_px (-1071573317/5000000000) (-1045359533/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (123287193/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (166210647/5000000000) := imul_nn (123287193/5000000000) (166210647/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (20083517/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (939704753/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1539162391/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4039334603/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3445151/16777216) := rpow_mid 13 (by norm_num) rp151 rp152 h1 h2
  have hx13r : (36363287040718912023/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1456121750231421511/40960000000000000) := imul_nn (36363287040718912023/1024000000000000000) (1456121750231421511/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4294015/1048576) (4335233/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8427/2048) (20609/1048576) (by norm_num) hx13
  have hc13r : (-1447357457/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5463393293/10000000000) := cos_encl2 _ (8427/2048) (isub (-1447357457/2500000000) (-5463393293/10000000000) (imul_py (-5626954971/10000000000) (-112517363/200000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-162474857/10000000000) (162474857/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2094309047/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4077226047/5000000000) := sin_encl2 _ (8427/2048) (iadd (-2094309047/2500000000) (-4077226047/5000000000) (imul_py (-8266642473/10000000000) (-8265045809/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-22118743/2000000000) (22118743/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1447357457/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5463393293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2094309047/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4077226047/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-148605257/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1099632387/10000000000) := imul_px (-148605257/1250000000) (-1099632387/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1720240333/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-205158661/1250000000) := imul_px (-1720240333/10000000000) (-205158661/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-1088424471/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-79963817/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1358084449/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (479613063/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3291125/16777216) := rpow_mid 14 (by norm_num) rp153 rp154 h1 h2
  have hx14r : (467673947024277683/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1872741057528861863/51200000000000000) := imul_nn (467673947024277683/12800000000000000) (1872741057528861863/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5369859/1048576) (5411837/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10529/2048) (20989/1048576) (by norm_num) hx14
  have hc14r : (198711259/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2169579973/5000000000) := cos_encl2 _ (10529/2048) (isub (198711259/500000000) (2169579973/5000000000) (imul_nn (2078138079/5000000000) (519638621/1250000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-91025489/5000000000) (91025489/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9178179597/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-563120913/625000000) := sin_encl2 _ (10529/2048) (iadd (-9178179597/10000000000) (-563120913/625000000) (imul_py (-9094968117/10000000000) (-1136643261/1250000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-2080287/250000000) (2080287/250000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (198711259/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2169579973/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9178179597/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-563120913/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (381849379/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (851197111/10000000000) := imul_nn (381849379/5000000000) (851197111/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-450112467/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-865687721/5000000000) := imul_px (-450112467/2500000000) (-865687721/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-324725713/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (691269477/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-442365419/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (666689873/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-264626597/10000000000) (124309063/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-1532781057/2500000000) (9240230491/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (2672945653/2500000000) (5958379777/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (4296031787/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (5320324777/2500000000) := iadd (4296031787/10000000000) (5320324777/2500000000) (iadd (-255830033/400000000) (4682269777/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4500653987/10000000000) (4790450221/5000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-127608609/5000000000) (42335753/2500000000) hM hI14 (by norm_num)
  have f3 := icmul (-3150787269/1250000000) (-6059814047/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (19569259189/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (8760603953/2500000000) := isub (19569259189/10000000000) (8760603953/2500000000) (isub (-4669996999/10000000000) (491805883/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (79/128) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (15/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-65169779/2000000000) (-143193517/5000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-3119248627/1250000000) (-23970419571/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-25279837911/10000000000) (-4851361321/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (66082503/62500000) (46083889/39062500) hT hr14 (by norm_num)
  have v2 := imul_nx (64926579/1000000000) (172308679/2500000000) hM hi14 (by norm_num)
  have hYI := isub (2470991441/2500000000) (5574104897/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-245/1024) (-237/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-15386805439/80000000) (-479769747257/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (811214447/250000000) (8662414551/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-32743010843/2000000000) (-73279912021/5000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-3119248627/5000000000) (-2809033543/5000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-169953551469/10000000000) (-19022236391/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1239046931/5000000000) (2949368897/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (166132311643/5000000000) (34628964777/1000000000) hw hi14 (by norm_num)
  have hZI := isub (-85952888477/2500000000) (-329315254389/10000000000) g3 g4 (by norm_num)
  have hPR2 : (7706403403/5000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (8253849321/2500000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (11948656947/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (28140223083/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7706403403/5000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (11948656947/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (79/128) (5/8) (28385/2048) (3291125/16777216) (7706403403/5000000000) (11948656947/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (79/128)) (h3 : (28385/2048) ≤ t) (h4 : t ≤ (111/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28385/2048) ≤ t ∧ t ≤ (111/8) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-49/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp101 rp102 h1 h2
  have hx2r : (1967498272016761239/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (38469668521126287/4000000000000000) := imul_nn (1967498272016761239/204800000000000000) (38469668521126287/4000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3485193/1048576) (3496439/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3409/1024) (5623/1048576) (by norm_num) hx2
  have hc2r : (-2458678223/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4907289447/5000000000) := cos_encl2 _ (3409/1024) (isub (-2458678223/2500000000) (-4907289447/5000000000) (imul_py (-392988661/400000000) (-9824575261/10000000000) pt45.1 hd2.1 (by norm_num)) (imul_nx (-9996367/10000000000) (9996367/10000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-479201411/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-56606517/312500000) := sin_encl2 _ (3409/1024) (iadd (-479201411/2500000000) (-56606517/312500000) (imul_py (-116507531/625000000) (-466023423/2500000000) pt45.2 hd2.1 (by norm_num)) (imul_nx (-13171287/2500000000) (13171287/2500000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2458678223/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4907289447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-479201411/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-56606517/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6446464909/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6398521127/10000000000) := imul_px (-6446464909/10000000000) (-6398521127/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1256429187/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-36904079/312500000) := imul_px (-1256429187/10000000000) (-36904079/312500000) hp2 hs2 (by norm_num)
  have hS2 : (3553535091/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3601478873/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1256429187/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-36904079/312500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp103 rp104 h1 h2
  have hx3r : (3118410981381784753/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (121945964042258889/8000000000000000) := imul_nn (3118410981381784753/204800000000000000) (121945964042258889/8000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1394625/524288) (1403455/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5465/2048) (4415/524288) (by norm_num) hx3
  have hc3r : (-2234952701/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-553921883/625000000) := cos_encl2 _ (5465/2048) (isub (-2234952701/2500000000) (-553921883/625000000) (imul_py (-139084973/156250000) (-445056133/500000000) pt48.1 hd3.1 (by norm_num)) (imul_px (-9593133/2500000000) (9593133/2500000000) pt48.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (179267067/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (185270211/400000000) := sin_encl2 _ (5465/2048) (iadd (179267067/400000000) (185270211/400000000) (imul_nn (4556635191/10000000000) (4556796759/10000000000) pt48.2 hd3.1 (by norm_num)) (imul_nx (-18739629/2500000000) (18739629/2500000000) pt48.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2234952701/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-553921883/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (179267067/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (185270211/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2288509349/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2249391909/5000000000) := imul_px (-2288509349/5000000000) (-2249391909/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2274925301/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2371373507/10000000000) := imul_nn (2274925301/10000000000) (2371373507/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1023483607/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-179460989/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (509248057/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1190442979/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp105 rp106 h1 h2
  have hx4r : (3934996544036162283/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7693933704220329/400000000000000) := imul_nn (3934996544036162283/204800000000000000) (7693933704220329/400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (95497/262144) (101111/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (3/8) (2807/262144) (by norm_num) hx4
  have hc4r : (4632661417/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9344296153/10000000000) := cos_encl2 _ (3/8) (isub (4632661417/5000000000) (9344296153/10000000000) (imul_nn (9304542767/10000000000) (465253811/500000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-39219933/10000000000) (39219933/10000000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3562877899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3762362701/10000000000) := sin_encl2 _ (3/8) (iadd (3562877899/10000000000) (3762362701/10000000000) (imul_nn (3662515309/10000000000) (3662725291/10000000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-9963741/1000000000) (9963741/1000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4632661417/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9344296153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3562877899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3762362701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (984501741/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (250926447/625000000) := imul_nn (984501741/2500000000) (250926447/625000000) hp4 hc4 (by norm_num)
  have hi4 : (757158613/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1616517781/10000000000) := imul_nn (757158613/5000000000) (1616517781/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2914523357/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3117518207/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (126640667/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (70174019/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp107 rp108 h1 h2
  have hx5r : (9136779028883089059/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (17864760828028389/800000000000000) := imul_nn (9136779028883089059/409600000000000000) (17864760828028389/800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (885/256) (3565/1024) hx5r (by norm_num)
  have hd5 := dtrig _ (7105/2048) (25/2048) (by norm_num) hx5
  have hc5r : (-9507310421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9428036931/10000000000) := cos_encl2 _ (7105/2048) (isub (-9507310421/10000000000) (-9428036931/10000000000) (imul_py (-2367006597/2500000000) (-2366830241/2500000000) pt54.1 hd5.1 (by norm_num)) (imul_nx (-39284033/10000000000) (39284033/10000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3333724459/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3102331699/10000000000) := sin_encl2 _ (7105/2048) (iadd (-3333724459/10000000000) (-3102331699/10000000000) (imul_py (-643629593/2000000000) (-3217908193/10000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-57788247/5000000000) (57788247/5000000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9507310421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9428036931/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3333724459/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3102331699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1782760391/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3491608321/10000000000) := imul_px (-1782760391/5000000000) (-3491608321/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-625122317/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-8975993/78125000) := imul_px (-625122317/5000000000) (-8975993/78125000) hp5 hs5 (by norm_num)
  have hS5 : (-26039897/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-187045057/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (641284353/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (207254207/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp109 rp110 h1 h2
  have hx6r : (10171818506802365917/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (39777060216882579/1600000000000000) := imul_nn (10171818506802365917/409600000000000000) (39777060216882579/1600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6274661/1048576) (6303131/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12283/2048) (14235/1048576) (by norm_num) hx6
  have hc6r : (9555718123/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9633102913/10000000000) := cos_encl2 _ (12283/2048) (isub (9555718123/10000000000) (9633102913/10000000000) (imul_nn (1918793689/2000000000) (9594852591/10000000000) pt57.1 hd6.1 (by norm_num)) (imul_nx (-19125161/5000000000) (19125161/5000000000) pt57.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-184240233/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343536607/5000000000) := sin_encl2 _ (12283/2048) (iadd (-184240233/625000000) (-1343536607/5000000000) (imul_py (-2817588289/10000000000) (-2817328653/10000000000) pt57.2 hd6.1 (by norm_num)) (imul_px (-130255439/10000000000) (130255439/10000000000) pt57.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9555718123/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9633102913/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-184240233/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1343536607/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (632452471/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3232812099/10000000000) := imul_nn (632452471/2000000000) (3232812099/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-24731971/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-5557687/62500000) := imul_px (-24731971/250000000) (-5557687/62500000) hp6 hs6 (by norm_num)
  have hS6 : (251126493/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (571744397/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (146644933/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (96100467/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp111 rp112 h1 h2
  have hx7r : (11046931916181709583/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (53999006636309661/2000000000000000) := imul_nn (11046931916181709583/409600000000000000) (53999006636309661/2000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1926553/1048576) (1957479/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3793/2048) (15463/1048576) (by norm_num) hx7
  have hc7r : (-364660339/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2633636111/10000000000) := cos_encl2 _ (3793/2048) (isub (-364660339/1250000000) (-2633636111/10000000000) (imul_py (-2775610311/10000000000) (-86728391/312500000) pt60.1 hd7.1 (by norm_num)) (imul_px (-141672401/10000000000) (141672401/10000000000) pt60.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9565104469/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4824005533/5000000000) := sin_encl2 _ (3793/2048) (iadd (9565104469/10000000000) (4824005533/5000000000) (imul_nn (2401508867/2500000000) (9607080067/10000000000) pt60.2 hd7.1 (by norm_num)) (imul_nx (-40930999/10000000000) (40930999/10000000000) pt60.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-364660339/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2633636111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9565104469/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4824005533/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-445622543/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-792449443/10000000000) := imul_px (-445622543/5000000000) (-792449443/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2878097577/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1473758853/5000000000) := imul_nn (2878097577/10000000000) (1473758853/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (405004961/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1033136271/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3171387443/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1858160721/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp113 rp114 h1 h2
  have hx8r : (11804989632111120977/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (230818011126560697/8000000000000000) := imul_nn (11804989632111120977/409600000000000000) (230818011126560697/8000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3866845/1048576) (3900195/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7585/2048) (16675/1048576) (by norm_num) hx8
  have hc8r : (-854654459/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2093996627/2500000000) := cos_encl2 _ (7585/2048) (isub (-854654459/1000000000) (-2093996627/2500000000) (imul_py (-4230900263/5000000000) (-2115182643/2500000000) pt63.1 hd8.1 (by norm_num)) (imul_nx (-662063/78125000) (662063/78125000) pt63.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5463534941/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-207749329/400000000) := sin_encl2 _ (7585/2048) (iadd (-5463534941/10000000000) (-207749329/400000000) (imul_py (-1065794199/2000000000) (-5328297171/10000000000) pt63.2 hd8.1 (by norm_num)) (imul_nx (-67281973/5000000000) (67281973/5000000000) pt63.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-854654459/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2093996627/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5463534941/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-207749329/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2406968273/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-464183737/2000000000) := imul_px (-2406968273/10000000000) (-464183737/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1538698491/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-719570911/5000000000) := imul_px (-1538698491/10000000000) (-719570911/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-786948429/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-254646143/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (204086119/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (113858981/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (3118410981383101817/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (243891928084419321/8000000000000000) := imul_nn (3118410981383101817/102400000000000000) (243891928084419321/8000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1394625/262144) (1403455/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5465/1024) (4415/262144) (by norm_num) hx9
  have hc9r : (2854831553/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5983748949/10000000000) := cos_encl2 _ (5465/1024) (isub (2854831553/5000000000) (5983748949/10000000000) (imul_nn (2923145697/5000000000) (5847120661/10000000000) pt66.1 hd9.1 (by norm_num)) (imul_nx (-2134817/156250000) (2134817/156250000) pt66.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4105442783/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8012781917/10000000000) := sin_encl2 _ (5465/1024) (iadd (-4105442783/5000000000) (-8012781917/10000000000) (imul_py (-2028102253/2500000000) (-8111258471/10000000000) pt66.2 hd9.1 (by norm_num)) (imul_px (-49238277/5000000000) (49238277/5000000000) pt66.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2854831553/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5983748949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4105442783/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8012781917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (735586367/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (313698271/2000000000) := imul_nn (735586367/5000000000) (313698271/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2152279973/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2064602773/10000000000) := imul_px (-2152279973/10000000000) (-2064602773/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (136844861/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (328461303/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-519591021/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (212576847/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp117 rp118 h1 h2
  have hx10r : (1307177557292188547/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (127793472661219059/4000000000000000) := imul_nn (1307177557292188547/40960000000000000) (127793472661219059/4000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (521755/1048576) (558565/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1055/2048) (18405/1048576) (by norm_num) hx10
  have hc10r : (8614440781/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8788726207/10000000000) := cos_encl2 _ (1055/2048) (isub (8614440781/10000000000) (8788726207/10000000000) (imul_nn (8700913233/10000000000) (1740450751/2000000000) pt69.1 hd10.1 (by norm_num)) (imul_px (-21618113/2500000000) (21618113/2500000000) pt69.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4773034169/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5079283527/10000000000) := sin_encl2 _ (1055/2048) (iadd (4773034169/10000000000) (5079283527/10000000000) (imul_nn (2462889699/5000000000) (2463269149/5000000000) pt69.2 hd10.1 (by norm_num)) (imul_px (-152745229/10000000000) (152745229/10000000000) pt69.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8614440781/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8788726207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4773034169/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5079283527/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2079884943/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2160484889/10000000000) := imul_nn (2079884943/10000000000) (2160484889/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (576204663/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1248612717/10000000000) := imul_nn (576204663/5000000000) (1248612717/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (43189207/156250000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3474330101/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (126563661/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (365297391/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp119 rp120 h1 h2
  have hx11r : (6806425731835516409/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (266166375280718193/8000000000000000) := imul_nn (6806425731835516409/204800000000000000) (266166375280718193/8000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1906909/1048576) (1945379/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1881/1024) (19235/1048576) (by norm_num) hx11
  have hc11r : (-561372053/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2452453711/10000000000) := cos_encl2 _ (1881/1024) (isub (-561372053/2000000000) (-2452453711/10000000000) (imul_py (-2629878227/10000000000) (-2629435749/10000000000) pt72.1 hd11.1 (by norm_num)) (imul_px (-88491019/5000000000) (88491019/5000000000) pt72.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9598125963/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9696233819/10000000000) := sin_encl2 _ (1881/1024) (iadd (9598125963/10000000000) (9696233819/10000000000) (imul_nn (4823184127/5000000000) (1205998941/1250000000) pt72.2 hd11.1 (by norm_num)) (imul_nx (-48242291/10000000000) (48242291/10000000000) pt72.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-561372053/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2452453711/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9598125963/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9696233819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-81382759/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-279148919/5000000000) := imul_px (-81382759/1250000000) (-279148919/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1092500331/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (281134857/1250000000) := imul_nn (1092500331/5000000000) (281134857/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (264130897/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2916032263/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2817818967/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (185513421/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp121 rp122 h1 h2
  have hx12r : (14106815050841156651/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (275824638126567123/8000000000000000) := imul_nn (14106815050841156651/409600000000000000) (275824638126567123/8000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (24777/8192) (25087/8192) hx12r (by norm_num)
  have hd12 := dtrig _ (6233/2048) (155/8192) (by norm_num) hx12
  have hc12r : (-623151499/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9931565887/10000000000) := cos_encl2 _ (6233/2048) (isub (-623151499/625000000) (-9931565887/10000000000) (imul_py (-9951885631/10000000000) (-124376303/125000000) pt75.1 hd12.1 (by norm_num)) (imul_px (-18538353/10000000000) (18538353/10000000000) pt75.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (395653903/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (46723217/400000000) := sin_encl2 _ (6233/2048) (iadd (395653903/5000000000) (46723217/400000000) (imul_nn (122450803/1250000000) (979781807/10000000000) pt75.2 hd12.1 (by norm_num)) (imul_nx (-94149309/5000000000) (94149309/5000000000) pt75.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-623151499/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9931565887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (395653903/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (46723217/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2193248717/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-428538857/2000000000) := imul_px (-2193248717/10000000000) (-428538857/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (42680347/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (256949043/10000000000) := imul_nn (42680347/2500000000) (256949043/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-80201541/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (386668989/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (597708071/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3967217463/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp123 rp124 h1 h2
  have hx13r : (14561217502303820523/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (28470937867832973/800000000000000) := imul_nn (14561217502303820523/409600000000000000) (28470937867832973/800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (541837/131072) (546931/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4253/1024) (2547/131072) (by norm_num) hx13
  have hc13r : (-683588021/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5138232263/10000000000) := cos_encl2 _ (4253/1024) (isub (-683588021/1250000000) (-5138232263/10000000000) (imul_py (-2651984459/5000000000) (-5302967513/10000000000) pt78.1 hd13.1 (by norm_num)) (imul_nx (-658941/40000000) (658941/40000000) pt78.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2145140407/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8372826883/10000000000) := sin_encl2 _ (4253/1024) (iadd (-2145140407/2500000000) (-8372826883/10000000000) (imul_py (-8477494543/10000000000) (-529743373/625000000) pt78.2 hd13.1 (by norm_num)) (imul_nx (-20613417/2000000000) (20613417/2000000000) pt78.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-683588021/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5138232263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2145140407/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8372826883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-143214023/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1055119057/10000000000) := imul_px (-143214023/1250000000) (-1055119057/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1797656941/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1719332399/10000000000) := imul_px (-1797656941/10000000000) (-1719332399/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-49036549/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-281781079/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (595441707/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (280985633/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp125 rp126 h1 h2
  have hx14r : (187274105752756183/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (36616920448424109/1000000000000000) := imul_nn (187274105752756183/5120000000000000) (36616920448424109/1000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2705873/524288) (2726959/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10611/2048) (10543/524288) (by norm_num) hx14
  have hc14r : (2168760473/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2348616731/5000000000) := cos_encl2 _ (10611/2048) (isub (2168760473/5000000000) (2348616731/5000000000) (imul_nn (2258460237/5000000000) (2258916967/5000000000) pt81.1 hd14.1 (by norm_num)) (imul_nx (-22424941/1250000000) (22424941/1250000000) pt81.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9012126543/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8828622911/10000000000) := sin_encl2 _ (10611/2048) (iadd (-9012126543/10000000000) (-8828622911/10000000000) (imul_py (-4460638311/5000000000) (-139366763/156250000) pt81.2 hd14.1 (by norm_num)) (imul_px (-90849921/10000000000) (90849921/10000000000) pt81.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2168760473/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2348616731/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9012126543/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8828622911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (8508743/100000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (940634019/10000000000) := imul_nn (8508743/100000000) (940634019/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1804703317/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1731875981/10000000000) := imul_px (-1804703317/10000000000) (-1731875981/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-15001577/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (32942647/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-613819903/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (516009083/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp127 rp128 h1 h2
  have hx15r : (15373600991651915467/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1174193641884549/31250000000000) := imul_nn (15373600991651915467/409600000000000000) (1174193641884549/31250000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6414259/1048576) (6457421/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6285/1024) (21581/1048576) (by norm_num) hx15
  have hc15r : (394496647/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9924187993/10000000000) := cos_encl2 _ (6285/1024) (isub (394496647/400000000) (9924187993/10000000000) (imul_nn (4946127151/5000000000) (4947174933/5000000000) pt84.1 hd15.1 (by norm_num)) (imul_nx (-29838127/10000000000) (29838127/10000000000) pt84.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1653410693/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1245827553/10000000000) := sin_encl2 _ (6285/1024) (iadd (-1653410693/10000000000) (-1245827553/10000000000) (imul_py (-28995453/200000000) (-362366399/2500000000) pt84.2 hd15.1 (by norm_num)) (imul_px (-203638043/10000000000) (203638043/10000000000) pt84.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394496647/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9924187993/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1653410693/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1245827553/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (370803733/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1905525447/10000000000) := imul_nn (370803733/2000000000) (1905525447/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-317468407/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-11710049/500000000) := imul_px (-317468407/10000000000) (-11710049/500000000) hp15 hs15 (by norm_num)
  have hS15 : (36974481/250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2564378387/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-93128831/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (281808103/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 16 (by norm_num) rp155 rp156 h1 h2
  have hx16r : (7869993088074953017/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (76939337042178759/2000000000000000) := imul_nn (7869993088074953017/204800000000000000) (76939337042178759/2000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (190961/262144) (201999/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1535/2048) (5519/262144) (by norm_num) hx16
  have hc16r : (14350323/20000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7463648447/10000000000) := cos_encl2 _ (1535/2048) (isub (14350323/20000000) (7463648447/10000000000) (imul_nn (914824227/1250000000) (7320216131/10000000000) pt87.1 hd16.1 (by norm_num)) (imul_px (-35858079/2500000000) (35858079/2500000000) pt87.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3328594707/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (69669289/100000000) := sin_encl2 _ (1535/2048) (iadd (3328594707/5000000000) (69669289/100000000) (imul_nn (272452169/400000000) (6812814089/10000000000) pt87.2 hd16.1 (by norm_num)) (imul_px (-154114811/10000000000) (154114811/10000000000) pt87.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (14350323/20000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (7463648447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3328594707/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (69669289/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (162021813/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1377814829/10000000000) := imul_nn (162021813/1250000000) (1377814829/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1202604177/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (257223743/2000000000) := imul_nn (1202604177/10000000000) (257223743/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (173447109/625000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (61596769/156250000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (271315867/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (783963409/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2919455/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2984801/16777216) := rpow_mid 17 (by norm_num) rp157 rp158 h1 h2
  have hx17r : (4021038038550450463/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (314486681190339321/8000000000000000) := imul_nn (4021038038550450463/102400000000000000) (314486681190339321/8000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1645041/1048576) (1690127/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3257/2048) (22543/1048576) (by norm_num) hx17
  have hc17r : (-205145199/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3929261/2000000000) := cos_encl2 _ (3257/2048) (isub (-205145199/5000000000) (3929261/2000000000) (imul_py (-195344619/10000000000) (-97649737/5000000000) pt90.1 hd17.1 (by norm_num)) (imul_px (-214945779/10000000000) (214945779/10000000000) pt90.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9991581663/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5001145747/5000000000) := sin_encl2 _ (3257/2048) (iadd (9991581663/10000000000) (5001145747/5000000000) (imul_nn (1999156263/2000000000) (4999045921/5000000000) pt90.2 hd17.1 (by norm_num)) (imul_nx (-1049913/2500000000) (1049913/2500000000) pt90.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-205145199/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (3929261/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9991581663/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (5001145747/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-36496973/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (699047/2000000000) := imul_px (-36496973/5000000000) (699047/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1738665881/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1779487709/10000000000) := imul_nn (1738665881/10000000000) (1779487709/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1351079899/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3945688451/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (502495437/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3347414527/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-192660569/1250000000) (-1034420547/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (1114322889/400000000) (46445376563/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-620448541/5000000000) (11883799/2000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (25075890591/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (45470375011/10000000000) := iadd (25075890591/10000000000) (45470375011/10000000000) (iadd (26316787673/10000000000) (2838184751/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9362891341/2500000000) (27373213629/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-6537919/50000000) (-769446137/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (29557319977/10000000000) (30251291053/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (62263441/78125000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (26496691081/10000000000) := isub (62263441/78125000) (26496691081/10000000000) (isub (38221011501/10000000000) (28027005529/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (79/128) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-1365327/10000000000) (28513261/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (12048835701/5000000000) (24690391963/10000000000) hT hi17 (by norm_num)
  have hY := iadd (963852243/400000000) (3089863153/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1012791001/10000000000) (24248193/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-695112387/10000000000) (-83197879/1250000000) hM hi17 (by norm_num)
  have hYI := isub (-347207969/10000000000) (743608773/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-75340271/312500000) (-2332763671/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-120472946167/625000000) (-96164543271/500000000) hm hsq (by norm_num)
  have hwi := imul_nn (30318450927/10000000000) (1665/512) hT h2s (by norm_num)
  have g1 := imul_nx (-673730013/10000000000) (3517518291/2500000000) hw hr17 (by norm_num)
  have g2 := imul_nn (5271365619/10000000000) (5786810617/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (2298817803/5000000000) (19856883781/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-237372891/10000000000) (11366341/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-171504101577/5000000000) (-167198010347/5000000000) hw hi17 (by norm_num)
  have hZI := isub (334158647803/10000000000) (68603913899/2000000000) g3 g4 (by norm_num)
  have hPR2 : (796185963/625000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (837988991/250000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1154493581/1250000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (3543970443/1250000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (796185963/625000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1154493581/1250000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (39/64) (79/128) (111/8) (2984801/16777216) (796185963/625000000) (1154493581/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

end RB2_G4x_c49
end EM

#print axioms EM.RB2_G4x_c49.tile0
#print axioms EM.RB2_G4x_c49.tile1
#print axioms EM.RB2_G4x_c49.tile2
#print axioms EM.RB2_G4x_c49.tile3
#print axioms EM.RB2_G4x_c49.tile4
#print axioms EM.RB2_G4x_c49.tile5
