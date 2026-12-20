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
namespace RB2_G4x_c52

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

theorem pt0 : ((-312306803/312500000) ≤ Real.cos (3253/1024) ∧ Real.cos (3253/1024) ≤ (-1998763539/2000000000)) ∧ ((-351579119/10000000000) ≤ Real.sin (3253/1024) ∧ Real.sin (3253/1024) ≤ (-175789559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (23/32) 23 32 (10194231/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 22 32 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1888803717/2500000000) ≤ Real.cos (4971/2048) ∧ Real.cos (4971/2048) ≤ (-7555214867/10000000000)) ∧ ((1310247737/2000000000) ≤ Real.sin (4971/2048) ∧ Real.sin (4971/2048) ≤ (3275619343/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (23/32) 23 32 (3808543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 22 32 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((155863921/156250000) ≤ Real.cos (9/128) ∧ Real.cos (9/128) ≤ (1995058189/2000000000)) ∧ ((351272893/5000000000) ≤ Real.sin (9/128) ∧ Real.sin (9/128) ≤ (702545787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (23/32) 23 32 (6194255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 22 32 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1249597377/1250000000) ≤ Real.cos (3191/1024) ∧ Real.cos (3191/1024) ≤ (-1999355803/2000000000)) ∧ ((63447477/2500000000) ≤ Real.sin (3191/1024) ∧ Real.sin (3191/1024) ≤ (253789909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (23/32) 23 32 (5276367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 22 32 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((7783938117/10000000000) ≤ Real.cos (5739/1024) ∧ Real.cos (5739/1024) ≤ (3891969059/5000000000)) ∧ ((-6277762929/10000000000) ≤ Real.sin (5739/1024) ∧ Real.sin (5739/1024) ≤ (-392360183/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (23/32) 23 32 (4628321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 22 32 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((727367957/5000000000) ≤ Real.cos (1459/1024) ∧ Real.cos (1459/1024) ≤ (290947183/2000000000)) ∧ ((197872427/200000000) ≤ Real.sin (1459/1024) ∧ Real.sin (1459/1024) ≤ (9893621351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (23/32) 23 32 (4142909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 22 32 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4971954307/5000000000) ≤ Real.cos (6651/2048) ∧ Real.cos (6651/2048) ≤ (-9943908613/10000000000)) ∧ ((-1057677401/10000000000) ≤ Real.sin (6651/2048) ∧ Real.sin (6651/2048) ≤ (-5288387/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (23/32) 23 32 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 22 32 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((355271941/2500000000) ≤ Real.cos (9943/2048) ∧ Real.cos (9943/2048) ≤ (284217553/2000000000)) ∧ ((-9898510473/10000000000) ≤ Real.sin (9943/2048) ∧ Real.sin (9943/2048) ≤ (-1237313809/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (23/32) 23 32 (3458261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 22 32 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-4992116857/5000000000) ≤ Real.cos (6549/2048) ∧ Real.cos (6549/2048) ≤ (-9984233713/10000000000)) ∧ ((-112263469/2000000000) ≤ Real.sin (6549/2048) ∧ Real.sin (6549/2048) ≤ (-17541167/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt25 : ((-7771605959/10000000000) ≤ Real.cos (315/128) ∧ Real.cos (315/128) ≤ (-3885802979/5000000000)) ∧ ((1258604637/2000000000) ≤ Real.sin (315/128) ∧ Real.sin (315/128) ≤ (3146511593/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt26 : ((9937004537/10000000000) ≤ Real.cos (115/1024) ∧ Real.cos (115/1024) ≤ (4968502269/5000000000)) ∧ ((560343827/5000000000) ≤ Real.sin (115/1024) ∧ Real.sin (115/1024) ≤ (224137531/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt27 : ((-4998682369/5000000000) ≤ Real.cos (6481/2048) ∧ Real.cos (6481/2048) ≤ (-9997364737/10000000000)) ∧ ((-22956111/1000000000) ≤ Real.sin (6481/2048) ∧ Real.sin (6481/2048) ≤ (-229561109/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((253518479/312500000) ≤ Real.cos (11589/2048) ∧ Real.cos (11589/2048) ≤ (8112591329/10000000000)) ∧ ((-730858463/1250000000) ≤ Real.sin (11589/2048) ∧ Real.sin (11589/2048) ≤ (-5846867703/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt29 : ((173600481/2000000000) ≤ Real.cos (3039/2048) ∧ Real.cos (3039/2048) ≤ (434001203/5000000000)) ∧ ((1992451473/2000000000) ≤ Real.sin (3039/2048) ∧ Real.sin (3039/2048) ≤ (4981128683/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((-9857611553/10000000000) ≤ Real.cos (1695/512) ∧ Real.cos (1695/512) ≤ (-308050361/312500000)) ∧ ((-1681515533/10000000000) ≤ Real.sin (1695/512) ∧ Real.sin (1695/512) ≤ (-420378883/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((518698881/2500000000) ≤ Real.cos (10079/2048) ∧ Real.cos (10079/2048) ≤ (82991821/400000000)) ∧ ((-9782393549/10000000000) ≤ Real.sin (10079/2048) ∧ Real.sin (10079/2048) ≤ (-2445598387/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((-9989464429/10000000000) ≤ Real.cos (51/16) ∧ Real.cos (51/16) ≤ (-2497366107/2500000000)) ∧ ((-458912233/10000000000) ≤ Real.sin (51/16) ∧ Real.sin (51/16) ≤ (-57364029/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp33 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 24 32 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((2:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2548559/4194304) :=
  rpow_hi 2 (by norm_num) (23/32) 23 32 (2548559/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt35 : ((-7662929541/10000000000) ≤ Real.cos (5005/2048) ∧ Real.cos (5005/2048) ≤ (-383146477/500000000)) ∧ ((1284982659/2000000000) ≤ Real.sin (5005/2048) ∧ Real.sin (5005/2048) ≤ (401557081/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp36 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 24 32 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((3:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (7617091/16777216) :=
  rpow_hi 3 (by norm_num) (23/32) 23 32 (7617091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt38 : ((9958342657/10000000000) ≤ Real.cos (187/2048) ∧ Real.cos (187/2048) ≤ (4979171329/5000000000)) ∧ ((911817693/10000000000) ≤ Real.sin (187/2048) ∧ Real.sin (187/2048) ≤ (455908847/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp39 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 24 32 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((4:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1548565/4194304) :=
  rpow_hi 4 (by norm_num) (23/32) 23 32 (1548565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt41 : ((-4999994701/5000000000) ≤ Real.cos (6431/2048) ∧ Real.cos (6431/2048) ≤ (-9999989401/10000000000)) ∧ ((14559343/10000000000) ≤ Real.sin (6431/2048) ∧ Real.sin (6431/2048) ≤ (909959/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp42 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 24 32 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((5:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1319093/4194304) :=
  rpow_hi 5 (by norm_num) (23/32) 23 32 (1319093/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt44 : ((993712917/1250000000) ≤ Real.cos (11533/2048) ∧ Real.cos (11533/2048) ≤ (7949703337/10000000000)) ∧ ((-47394399/78125000) ≤ Real.sin (11533/2048) ∧ Real.sin (11533/2048) ≤ (-6066483071/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp45 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 24 32 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((6:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2314163/8388608) :=
  rpow_hi 6 (by norm_num) (23/32) 23 32 (2314163/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt47 : ((231890237/2000000000) ≤ Real.cos (2979/2048) ∧ Real.cos (2979/2048) ≤ (579725593/5000000000)) ∧ ((4966278107/5000000000) ≤ Real.sin (2979/2048) ∧ Real.sin (2979/2048) ≤ (1986511243/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp48 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 24 32 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((7:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2071457/8388608) :=
  rpow_hi 7 (by norm_num) (23/32) 23 32 (2071457/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt50 : ((-4953003273/5000000000) ≤ Real.cos (6715/2048) ∧ Real.cos (6715/2048) ≤ (-1981201309/2000000000)) ∧ ((-1367857569/10000000000) ≤ Real.sin (6715/2048) ∧ Real.sin (6715/2048) ≤ (-42745549/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 24 32 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((8:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 8 (by norm_num) (23/32) 23 32 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt53 : ((874452797/5000000000) ≤ Real.cos (10011/2048) ∧ Real.cos (10011/2048) ≤ (349781119/2000000000)) ∧ ((-4922939397/5000000000) ≤ Real.sin (10011/2048) ∧ Real.sin (10011/2048) ≤ (-9845878793/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp54 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 24 32 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((9:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1729133/8388608) :=
  rpow_hi 9 (by norm_num) (23/32) 23 32 (1729133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt56 : ((4995060993/5000000000) ≤ Real.cos (12959/2048) ∧ Real.cos (12959/2048) ≤ (9990121987/10000000000)) ∧ ((222183871/5000000000) ≤ Real.sin (12959/2048) ∧ Real.sin (12959/2048) ≤ (444367743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 24 32 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((10:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1603025/8388608) :=
  rpow_hi 10 (by norm_num) (23/32) 23 32 (1603025/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((-2492562121/2500000000) ≤ Real.cos (103/32) ∧ Real.cos (103/32) ≤ (-9970248483/10000000000)) ∧ ((-77080813/1000000000) ≤ Real.sin (103/32) ∧ Real.sin (103/32) ≤ (-770808129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-997029013/1250000000) ≤ Real.cos (1277/512) ∧ Real.cos (1277/512) ≤ (-7976232103/10000000000)) ∧ ((3015780223/5000000000) ≤ Real.sin (1277/512) ∧ Real.sin (1277/512) ≤ (6031560447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((197623967/200000000) ≤ Real.cos (79/512) ∧ Real.cos (79/512) ≤ (9881198351/10000000000)) ∧ ((307370731/2000000000) ≤ Real.sin (79/512) ∧ Real.sin (79/512) ≤ (192106707/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((-9974244733/10000000000) ≤ Real.cos (6581/2048) ∧ Real.cos (6581/2048) ≤ (-2493561183/2500000000)) ∧ ((-71724613/1000000000) ≤ Real.sin (6581/2048) ∧ Real.sin (6581/2048) ≤ (-717246129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((4208709593/5000000000) ≤ Real.cos (2925/512) ∧ Real.cos (2925/512) ≤ (8417419187/10000000000)) ∧ ((-2699400593/5000000000) ≤ Real.sin (2925/512) ∧ Real.sin (2925/512) ≤ (-1079760237/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((139119927/5000000000) ≤ Real.cos (395/256) ∧ Real.cos (395/256) ≤ (55647971/2000000000)) ∧ ((9996128379/10000000000) ≤ Real.sin (395/256) ∧ Real.sin (395/256) ≤ (499806419/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((-4866669179/5000000000) ≤ Real.cos (1727/512) ∧ Real.cos (1727/512) ≤ (-9733338357/10000000000)) ∧ ((-458786417/2000000000) ≤ Real.sin (1727/512) ∧ Real.sin (1727/512) ≤ (-573483021/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((2719357233/10000000000) ≤ Real.cos (10215/2048) ∧ Real.cos (10215/2048) ≤ (1359678617/5000000000)) ∧ ((-9623154173/10000000000) ≤ Real.sin (10215/2048) ∧ Real.sin (10215/2048) ≤ (-2405788543/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((4944655183/5000000000) ≤ Real.cos (305/2048) ∧ Real.cos (305/2048) ≤ (9889310367/10000000000)) ∧ ((14837589/100000000) ≤ Real.sin (305/2048) ∧ Real.sin (305/2048) ≤ (1483758901/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp68 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (23/32) 23 32 (3206045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((10:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (1722623/8388608) :=
  rpow_hi 10 (by norm_num) (11/16) 22 32 (1722623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt70 : ((-2487967043/2500000000) ≤ Real.cos (6635/2048) ∧ Real.cos (6635/2048) ≤ (-9951868171/10000000000)) ∧ ((-122494891/1250000000) ≤ Real.sin (6635/2048) ∧ Real.sin (6635/2048) ≤ (-979959127/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-102150821/125000000) ≤ Real.cos (647/256) ∧ Real.cos (647/256) ≤ (-8172065679/10000000000)) ∧ ((5763448839/10000000000) ≤ Real.sin (647/256) ∧ Real.sin (647/256) ≤ (144086221/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((9807970773/10000000000) ≤ Real.cos (201/1024) ∧ Real.cos (201/1024) ≤ (4903985387/5000000000)) ∧ ((1950310053/10000000000) ≤ Real.sin (201/1024) ∧ Real.sin (201/1024) ≤ (975155027/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((-9927349/10000000) ≤ Real.cos (6681/2048) ∧ Real.cos (6681/2048) ≤ (-9927348999/10000000000)) ∧ ((-601610721/5000000000) ≤ Real.sin (6681/2048) ∧ Real.sin (6681/2048) ≤ (-1203221441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((4348763231/5000000000) ≤ Real.cos (11811/2048) ∧ Real.cos (11811/2048) ≤ (8697526463/10000000000)) ∧ ((-616859909/1250000000) ≤ Real.sin (11811/2048) ∧ Real.sin (11811/2048) ≤ (-4934879271/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-153806599/5000000000) ≤ Real.cos (205/128) ∧ Real.cos (205/128) ≤ (-307613197/10000000000)) ∧ ((4997633793/5000000000) ≤ Real.sin (205/128) ∧ Real.sin (205/128) ≤ (9995267587/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-2392410201/2500000000) ≤ Real.cos (7037/2048) ∧ Real.cos (7037/2048) ≤ (-9569640803/10000000000)) ∧ ((-90689497/312500000) ≤ Real.sin (7037/2048) ∧ Real.sin (7037/2048) ≤ (-2902063903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((1675965777/5000000000) ≤ Real.cos (10351/2048) ∧ Real.cos (10351/2048) ≤ (670386311/2000000000)) ∧ ((-9421494301/10000000000) ≤ Real.sin (10351/2048) ∧ Real.sin (10351/2048) ≤ (-94214943/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((4880847369/5000000000) ≤ Real.cos (7/32) ∧ Real.cos (7/32) ≤ (9761694739/10000000000)) ∧ ((217009581/1000000000) ≤ Real.sin (7/32) ∧ Real.sin (7/32) ≤ (2170095811/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((106158107/2500000000) ≤ Real.cos (1565/1024) ∧ Real.cos (1565/1024) ≤ (424632429/10000000000)) ∧ ((9990980297/10000000000) ≤ Real.sin (1565/1024) ∧ Real.sin (1565/1024) ≤ (4995490149/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp80 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (23/32) 23 32 (2993771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((11:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3226731/16777216) :=
  rpow_hi 11 (by norm_num) (11/16) 22 32 (3226731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (1745/128) ≤ t) (h4 : t ≤ (13991/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1745/128) ≤ t ∧ t ≤ (13991/1024) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (120954183007547943/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4848911101613314247/512000000000000000) := imul_nn (120954183007547943/12800000000000000) (4848911101613314247/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1659985/524288) (1671087/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3253/1024) (5551/524288) (by norm_num) hx2
  have hc2r : (-2499385027/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989535133/10000000000) := cos_encl2 _ (3253/1024) (isub (-2499385027/2500000000) (-9989535133/10000000000) (imul_py (-312306803/312500000) (-1998651509/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-930603/2500000000) (930603/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-228695293/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49149589/2000000000) := sin_encl2 _ (3253/1024) (iadd (-228695293/5000000000) (-49149589/2000000000) (imul_py (-351579119/10000000000) (-87889853/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-105811467/10000000000) (105811467/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2499385027/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9989535133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-228695293/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-49149589/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3103881603/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-242795059/400000000) := imul_px (-3103881603/5000000000) (-242795059/400000000) hp2 hc2 (by norm_num)
  have hi2 : (-71001777/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-14932223/1000000000) := imul_px (-71001777/2500000000) (-14932223/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (1896118397/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (157204941/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-71001777/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-14932223/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (191707844372422561/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15370684530767965009/1024000000000000000) := imul_nn (191707844372422561/12800000000000000) (15370684530767965009/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1263757/524288) (1281395/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4971/2048) (8819/524288) (by norm_num) hx3
  have hc3r : (-7665412649/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3721974119/5000000000) := cos_encl2 _ (4971/2048) (isub (-7665412649/10000000000) (-3721974119/5000000000) (imul_py (-1888803717/2500000000) (-7554146019/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-110197781/10000000000) (110197781/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6423226299/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3339162129/5000000000) := sin_encl2 _ (4971/2048) (iadd (6423226299/10000000000) (3339162129/5000000000) (imul_nn (6550311871/10000000000) (3275619343/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-31771393/2500000000) (31771393/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7665412649/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3721974119/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6423226299/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3339162129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-450220059/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3379654521/10000000000) := imul_px (-450220059/1250000000) (-3379654521/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2916232771/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3137955571/10000000000) := imul_nn (2916232771/10000000000) (3137955571/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (95238161/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (137617251/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2632225663/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2988633341/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (241908366015258171/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (969782220322041649/51200000000000000) := imul_nn (241908366015258171/12800000000000000) (969782220322041649/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (51503/1048576) (95953/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9/128) (22225/1048576) (by norm_num) hx4
  have hc4r : (4979079759/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990181693/10000000000) := cos_encl2 _ (9/128) (isub (4979079759/5000000000) (9990181693/10000000000) (imul_nn (4986525133/5000000000) (1995058189/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3722687/2500000000) (3722687/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (490957579/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (456988093/5000000000) := sin_encl2 _ (9/128) (iadd (490957579/10000000000) (456988093/5000000000) (imul_nn (351193989/5000000000) (702545787/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-211430399/10000000000) (211430399/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4979079759/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9990181693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (490957579/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (456988093/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (919153979/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (770348671/2000000000) := imul_nn (919153979/2500000000) (770348671/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (36252933/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (176193077/5000000000) := imul_nn (36252933/2000000000) (176193077/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1933546119/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4402212359/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (351686291/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (668203899/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (561693831439175283/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2251764583287794509/102400000000000000) := imul_nn (561693831439175283/25600000000000000) (2251764583287794509/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3241785/1048576) (3293383/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3191/1024) (25799/1048576) (by norm_num) hx5
  have hc5r : (-1250377903/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496877259/2500000000) := cos_encl2 _ (3191/1024) (isub (-1250377903/1250000000) (-2496877259/2500000000) (imul_py (-1249597377/1250000000) (-2498438311/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-390263/625000000) (390263/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (7753903/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (249874549/5000000000) := sin_encl2 _ (3191/1024) (iadd (7753903/10000000000) (249874549/5000000000) (imul_nn (63428273/2500000000) (253789909/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-245959189/10000000000) (245959189/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1250377903/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2496877259/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (7753903/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (249874549/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3308183817/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3141031449/10000000000) := imul_px (-3308183817/10000000000) (-3141031449/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2438571/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (82638111/5000000000) := imul_nn (2438571/10000000000) (82638111/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (558908421/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (126118091/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2815928899/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3506295717/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (625324054760265229/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5013701346796433899/204800000000000000) := imul_nn (625324054760265229/25600000000000000) (5013701346796433899/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5848079/1048576) (5905393/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5739/1024) (28657/1048576) (by norm_num) hx6
  have hc6r : (3804731717/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3977752947/5000000000) := cos_encl2 _ (5739/1024) (isub (3804731717/5000000000) (3977752947/5000000000) (imul_nn (778103121/1000000000) (3891969059/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-5361493/312500000) (5361493/312500000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-6490493637/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6062687793/10000000000) := sin_encl2 _ (5739/1024) (iadd (-6490493637/10000000000) (-6062687793/10000000000) (imul_py (-6277762929/10000000000) (-6275418501/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-53182677/2500000000) (53182677/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3804731717/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3977752947/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-6490493637/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6062687793/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2099218333/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (464214887/2000000000) := imul_nn (2099218333/10000000000) (464214887/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-236705859/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-83625511/500000000) := imul_px (-236705859/1250000000) (-83625511/500000000) hp6 hs6 (by norm_num)
  have hS6 : (1329063377/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (716451069/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (922282027/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1833785497/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (679122642019978271/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6806307223861337541/256000000000000000) := imul_nn (679122642019978271/25600000000000000) (6806307223861337541/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1462981/1048576) (1525051/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1459/1024) (31035/1048576) (by norm_num) hx7
  have hc7r : (580637217/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1747560221/10000000000) := cos_encl2 _ (1459/1024) (isub (580637217/5000000000) (1747560221/10000000000) (imul_nn (72704937/500000000) (290947183/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-146412153/5000000000) (146412153/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4923115859/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9936677581/10000000000) := sin_encl2 _ (1459/1024) (iadd (4923115859/5000000000) (9936677581/10000000000) (imul_nn (2472321987/2500000000) (9893621351/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-4305623/1000000000) (4305623/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (580637217/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1747560221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4923115859/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9936677581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (143380591/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (91718617/2000000000) := imul_nn (143380591/5000000000) (91718617/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2431395173/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2607573441/10000000000) := imul_nn (2431395173/10000000000) (2607573441/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (23006937/78125000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (404084843/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (8384193/25000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2220679469/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (725725098045936449/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29093466609655051457/1024000000000000000) := imul_nn (725725098045936449/25600000000000000) (29093466609655051457/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3372107/1048576) (3438517/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6651/2048) (33205/1048576) (by norm_num) hx8
  have hc8r : (-4988700913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9905429607/10000000000) := cos_encl2 _ (6651/2048) (isub (-4988700913/5000000000) (-9905429607/10000000000) (imul_py (-4971954307/5000000000) (-9938922819/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-8373303/2500000000) (8373303/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-686284363/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185563941/2500000000) := sin_encl2 _ (6651/2048) (iadd (-686284363/5000000000) (-185563941/2500000000) (imul_py (-1057677401/10000000000) (-1057147089/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-12595653/400000000) (12595653/400000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4988700913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9905429607/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-686284363/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185563941/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-597149951/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2222168941/10000000000) := imul_px (-597149951/2500000000) (-2222168941/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-328594303/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-166516523/10000000000) := imul_px (-328594303/10000000000) (-166516523/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (139072033/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1818679489/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3025082897/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (854968483/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (191707844372503529/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30741369061523520001/1024000000000000000) := imul_nn (191707844372503529/6400000000000000) (30741369061523520001/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5055821/1048576) (5125811/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9943/2048) (34995/1048576) (by norm_num) hx9
  have hc9r : (544972559/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (875719499/5000000000) := cos_encl2 _ (9943/2048) (isub (544972559/5000000000) (875719499/5000000000) (imul_nn (1420296351/10000000000) (284217553/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-330351233/10000000000) (330351233/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9945937619/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4922785391/5000000000) := sin_encl2 _ (9943/2048) (iadd (-9945937619/10000000000) (-4922785391/5000000000) (imul_py (-9898510473/10000000000) (-1236624741/1250000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-23713573/5000000000) (23713573/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (544972559/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (875719499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9945937619/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4922785391/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (224668663/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (77336337/2000000000) := imul_nn (224668663/10000000000) (77336337/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2195858329/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2029451933/10000000000) := imul_px (-2195858329/10000000000) (-2029451933/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (156191359/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1102680587/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (103653071/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1122695241/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-689175367/10000000000) (-109822049/5000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (2260932611/2000000000) (30678963119/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (2022017967/10000000000) (696027033/2000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (2527501131/2000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (16969727093/5000000000) := iadd (2527501131/2000000000) (16969727093/5000000000) (iadd (1326935961/1250000000) (30459319021/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2661659389/2500000000) (7533009811/2500000000) hT hS9 (by norm_num)
  have f2 := imul_py (-350842263/5000000000) (-233219409/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-19762724961/10000000000) (-18265067397/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (14572462181/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (50596448731/10000000000) := isub (14572462181/5000000000) (50596448731/10000000000) (isub (2175971393/2000000000) (3083372377/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-120838027/10000000000) (-63188061/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-937568783/312500000) (-345839221/125000000) hT hi9 (by norm_num)
  have hY := iadd (-30123039083/10000000000) (-27730325741/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3062865757/10000000000) (5283265093/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (142695839/2500000000) (21443929/312500000) hM hi9 (by norm_num)
  have hYI := isub (2376660029/10000000000) (4712481737/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-115/512) (-99/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-934522633553/5000000000) (-1860469360351/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5235/1024) (59776000977/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-72272557323/10000000000) (-20899458187/5000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-6562981481/5000000000) (-1037517663/1000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-17079704057/2000000000) (-13043523251/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (574287329/5000000000) (2311428479/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (75514662793/2000000000) (205207930853/5000000000) hw hi9 (by norm_num)
  have hZI := isub (-51158410881/1250000000) (-187630942743/5000000000) g3 g4 (by norm_num)
  have hPR2 : (5142388297/2000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (1940715211/400000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (919966863/400000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (4593347163/1000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5142388297/2000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (919966863/400000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (11/16) (23/32) (13991/1024) (14469/65536) (5142388297/2000000000) (919966863/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (13991/1024) ≤ t) (h4 : t ≤ (7011/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13991/1024) ≤ t ∧ t ≤ (7011/512) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4848911101600582437/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2429827441456003587/256000000000000000) := imul_nn (4848911101600582437/512000000000000000) (2429827441456003587/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1670999/524288) (1682089/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6549/2048) (5545/524288) (by norm_num) hx2
  have hc2r : (-4995085173/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977738677/10000000000) := cos_encl2 _ (6549/2048) (isub (-4995085173/5000000000) (-9977738677/10000000000) (imul_py (-4992116857/5000000000) (-9983675309/10000000000) pt24.1 hd2.1 (by norm_num)) (imul_nx (-742079/1250000000) (742079/1250000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-666913079/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-56961277/1250000000) := sin_encl2 _ (6549/2048) (iadd (-666913079/10000000000) (-56961277/1250000000) (imul_py (-112263469/2000000000) (-11225719/200000000) pt24.2 hd2.1 (by norm_num)) (imul_nx (-52797867/5000000000) (52797867/5000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4995085173/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9977738677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-666913079/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-56961277/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3101593553/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6062708671/10000000000) := imul_px (-3101593553/5000000000) (-6062708671/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-414105713/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-276888091/10000000000) := imul_px (-414105713/10000000000) (-276888091/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1898406447/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3937291329/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-414105713/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-276888091/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7685342265371243699/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7702370755858351989/512000000000000000) := imul_nn (7685342265371243699/512000000000000000) (7702370755858351989/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (80087/32768) (81193/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (315/128) (553/32768) (by norm_num) hx3
  have hc3r : (-984726051/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1532859361/2000000000) := cos_encl2 _ (315/128) (isub (-984726051/1250000000) (-1532859361/2000000000) (imul_py (-7771605959/10000000000) (-3885249627/5000000000) pt25.1 hd3.1 (by norm_num)) (imul_px (-106202449/10000000000) (106202449/10000000000) pt25.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6160971699/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1606044631/2500000000) := sin_encl2 _ (315/128) (iadd (6160971699/10000000000) (1606044631/2500000000) (imul_nn (6292127037/10000000000) (3146511593/5000000000) pt25.2 hd3.1 (by norm_num)) (imul_nx (-65577669/5000000000) (65577669/5000000000) pt25.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-984726051/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1532859361/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6160971699/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1606044631/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-925389807/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-347969579/1000000000) := imul_px (-925389807/2500000000) (-347969579/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (2797165589/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3018539683/10000000000) := imul_nn (2797165589/10000000000) (3018539683/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (47626833/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (457595539/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (595764969/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (342706449/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9697822203207670689/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485965488290889429/25600000000000000) := imul_nn (9697822203207670689/512000000000000000) (485965488290889429/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (95561/1048576) (139959/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (115/1024) (22199/1048576) (by norm_num) hx4
  have hc4r : (991105203/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9960730187/10000000000) := cos_encl2 _ (115/1024) (isub (991105203/1000000000) (9960730187/10000000000) (imul_nn (9934777679/10000000000) (4968502269/5000000000) pt26.1 hd4.1 (by norm_num)) (imul_px (-23725649/10000000000) (23725649/10000000000) pt26.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (910064001/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (332765041/2500000000) := sin_encl2 _ (115/1024) (iadd (910064001/10000000000) (332765041/2500000000) (imul_nn (112043651/1000000000) (224137531/2000000000) pt26.2 hd4.1 (by norm_num)) (imul_px (-210372509/10000000000) (210372509/10000000000) pt26.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (991105203/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9960730187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (910064001/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (332765041/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (914805883/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1920194121/5000000000) := imul_nn (914805883/2500000000) (1920194121/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (13440057/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (128298521/2500000000) := imul_nn (13440057/400000000) (128298521/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1877238599/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4297983781/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2719061301/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (813711419/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22517645832852439497/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1128376920408171489/51200000000000000) := imul_nn (22517645832852439497/1024000000000000000) (1128376920408171489/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (823143/262144) (835993/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6481/2048) (6425/262144) (by norm_num) hx5
  have hc5r : (-200059823/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997747111/2000000000) := cos_encl2 _ (6481/2048) (isub (-200059823/200000000) (-1997747111/2000000000) (imul_py (-4998682369/5000000000) (-9994361967/10000000000) pt27.1 hd5.1 (by norm_num)) (imul_nx (-1406603/2500000000) (1406603/2500000000) pt27.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-474590821/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (15537553/10000000000) := sin_encl2 _ (6481/2048) (iadd (-474590821/10000000000) (15537553/10000000000) (imul_py (-22956111/1000000000) (-114746079/5000000000) pt27.2 hd5.1 (by norm_num)) (imul_nx (-245029711/10000000000) (245029711/10000000000) pt27.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-200059823/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1997747111/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-474590821/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (15537553/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-330817321/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-98169287/312500000) := imul_px (-330817321/1000000000) (-98169287/312500000) hp5 hc5 (by norm_num)
  have hi5 : (-156955917/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1027711/2000000000) := imul_px (-156955917/10000000000) (1027711/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (111575997/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1156566597/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (320263173/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3259984231/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25068506733956649911/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2512405127752826679/102400000000000000) := imul_nn (25068506733956649911/1024000000000000000) (2512405127752826679/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1476239/262144) (1490545/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (11589/2048) (7153/262144) (by norm_num) hx6
  have hc6r : (1590006093/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4136066029/5000000000) := cos_encl2 _ (11589/2048) (isub (1590006093/2000000000) (4136066029/5000000000) (imul_nn (4054785597/5000000000) (8112591329/10000000000) pt28.1 hd6.1 (by norm_num)) (imul_nx (-159540729/10000000000) (159540729/10000000000) pt28.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-6068232167/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5623326583/10000000000) := sin_encl2 _ (11589/2048) (iadd (-6068232167/10000000000) (-5623326583/10000000000) (imul_py (-730858463/1250000000) (-2922345523/5000000000) pt28.2 hd6.1 (by norm_num)) (imul_px (-221364463/10000000000) (221364463/10000000000) pt28.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1590006093/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4136066029/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-6068232167/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5623326583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (438634073/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2413452331/10000000000) := imul_nn (438634073/2000000000) (2413452331/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1770449137/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-775651947/5000000000) := imul_px (-1770449137/10000000000) (-775651947/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2639474353/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (223126183/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (791656247/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1708680337/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27225228895419816589/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3410694013758261561/128000000000000000) := imul_nn (27225228895419816589/1024000000000000000) (3410694013758261561/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (762521/524288) (793447/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3039/2048) (15463/524288) (by norm_num) hx7
  have hc7r : (286902361/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (116182257/1000000000) := cos_encl2 _ (3039/2048) (isub (286902361/5000000000) (116182257/1000000000) (imul_nn (433812443/5000000000) (434001203/5000000000) pt29.1 hd7.1 (by norm_num)) (imul_px (-73455041/2500000000) (73455041/2500000000) pt29.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9932324213/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (199757153/200000000) := sin_encl2 _ (3039/2048) (iadd (9932324213/10000000000) (199757153/200000000) (imul_nn (9957924497/10000000000) (4981128683/5000000000) pt29.2 hd7.1 (by norm_num)) (imul_px (-6400071/2500000000) (6400071/2500000000) pt29.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (286902361/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (116182257/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9932324213/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (199757153/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (70846699/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (30488437/1000000000) := imul_nn (70846699/5000000000) (30488437/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (1226327281/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1310502033/5000000000) := imul_nn (1226327281/5000000000) (1310502033/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2781167751/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1937451649/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3244310809/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4329684403/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29093466609629503891/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14578964648723576997/512000000000000000) := imul_nn (29093466609629503891/1024000000000000000) (14578964648723576997/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3438117/1048576) (3504603/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1695/512) (33243/1048576) (by norm_num) hx8
  have hc8r : (-9910920633/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2449837157/2500000000) := cos_encl2 _ (1695/512) (isub (-9910920633/10000000000) (-2449837157/2500000000) (imul_py (-9857611553/10000000000) (-2463164427/2500000000) pt30.1 hd8.1 (by norm_num)) (imul_nx (-1332727/250000000) (1332727/250000000) pt30.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-997015673/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-136815469/1000000000) := sin_encl2 _ (1695/512) (iadd (-997015673/5000000000) (-136815469/1000000000) (imul_py (-1681515533/10000000000) (-1680670503/10000000000) pt30.2 hd8.1 (by norm_num)) (imul_nx (-312515813/10000000000) (312515813/10000000000) pt30.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9910920633/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2449837157/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-997015673/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-136815469/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2372684141/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-137398181/625000000) := imul_px (-2372684141/10000000000) (-137398181/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-95474613/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-76732433/2500000000) := imul_px (-95474613/2000000000) (-76732433/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (40848361/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (838266201/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (172933609/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4022754671/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7685342265374489611/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15404741511710485221/512000000000000000) := imul_nn (7685342265374489611/256000000000000000) (15404741511710485221/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5125569/1048576) (5195327/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10079/2048) (34879/1048576) (by norm_num) hx9
  have hc9r : (1748253927/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1200094651/5000000000) := cos_encl2 _ (10079/2048) (isub (1748253927/10000000000) (1200094651/5000000000) (imul_nn (259205963/1250000000) (82991821/400000000) pt31.1 hd9.1 (by norm_num)) (imul_nx (-325393777/10000000000) (325393777/10000000000) pt31.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9851407901/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-77663739/80000000) := sin_encl2 _ (10079/2048) (iadd (-9851407901/10000000000) (-77663739/80000000) (imul_py (-9782393549/10000000000) (-9776981727/10000000000) pt31.2 hd9.1 (by norm_num)) (imul_px (-4313397/625000000) (4313397/625000000) pt31.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1748253927/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1200094651/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9851407901/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-77663739/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (360364817/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1324781/25000000) := imul_nn (360364817/10000000000) (1324781/25000000) hp9 hc9 (by norm_num)
  have hi9 : (-2174988113/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2001087961/10000000000) := imul_px (-2174988113/10000000000) (-2001087961/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (768848427/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1103222401/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (591949631/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (202166671/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-689514001/10000000000) (-10811931/500000000) hM hS9 (by norm_num)
  have e2 := imul_nn (8087858679/10000000000) (27683408797/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (3243283353/10000000000) (11923029/25000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (10641628031/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (32236381777/10000000000) := iadd (10641628031/10000000000) (32236381777/10000000000) (iadd (3699172339/5000000000) (27467170177/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10504842131/10000000000) (6042728323/2000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-631770847/10000000000) (-166485833/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-19574893017/10000000000) (-18009791649/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (28681119613/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (50420305479/10000000000) := isub (28681119613/10000000000) (50420305479/10000000000) (isub (2667831991/2500000000) (15422706231/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1324781/80000000) (-25338151/2500000000) hM hr9 (by norm_num)
  have u2 := imul_px (-7445723467/2500000000) (-27341036779/10000000000) hT hi9 (by norm_num)
  have hY := iadd (-29948491493/10000000000) (-27442389383/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4923695463/10000000000) (7256280931/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (562805989/10000000000) (339841893/5000000000) hM hi9 (by norm_num)
  have hYI := isub (4244011677/10000000000) (3346737471/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-115/512) (-99/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-46933175087/250000000) (-373746553421/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10247314453/2000000000) (29954223633/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-497409429/50000000) (-67342554163/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-3257504017/2500000000) (-1281611099/1250000000) hwi hi9 (by norm_num)
  have hZ := iadd (-28127975467/2500000000) (-15519088591/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (923192899/5000000000) (793655727/2500000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (186974932129/5000000000) (408316391679/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-406470005881/10000000000) (-7415504827/200000000) g3 g4 (by norm_num)
  have hPR2 : (5830261463/2500000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (46492151201/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (674086593/312500000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (8973039111/2000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5830261463/2500000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (674086593/312500000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (11/16) (23/32) (7011/512) (14469/65536) (5830261463/2500000000) (674086593/312500000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1745/128) ≤ t) (h4 : t ≤ (7011/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1745/128) ≤ t ∧ t ≤ (7011/512) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp33 rp34 h1 h2
  have hx2r : (120954183007547943/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2429827441456003587/256000000000000000) := imul_nn (120954183007547943/12800000000000000) (2429827441456003587/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (415021/131072) (420563/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (51/16) (2771/131072) (by norm_num) hx2
  have hc2r : (-9999166317/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977530173/10000000000) := cos_encl2 _ (51/16) (isub (-9999166317/10000000000) (-9977530173/10000000000) (imul_py (-9989464429/10000000000) (-9987232061/10000000000) pt32.1 hd2.1 (by norm_num)) (imul_nx (-18949/19531250) (18949/19531250) pt32.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-670100023/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-247621887/10000000000) := sin_encl2 _ (51/16) (iadd (-670100023/10000000000) (-247621887/10000000000) (imul_py (-458912233/10000000000) (-458809677/10000000000) pt32.2 hd2.1 (by norm_num)) (imul_nx (-21118779/1000000000) (21118779/1000000000) pt32.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9999166317/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9977530173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-670100023/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-247621887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-607573159/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5932673557/10000000000) := imul_px (-607573159/1000000000) (-5932673557/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-407168733/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-7361841/500000000) := imul_px (-407168733/10000000000) (-7361841/500000000) hp2 hs2 (by norm_num)
  have hS2 : (392426841/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4067326443/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-407168733/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-7361841/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp36 rp37 h1 h2
  have hx3r : (191707844372422561/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7702370755858351989/512000000000000000) := imul_nn (191707844372422561/12800000000000000) (7702370755858351989/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (78983/32768) (81177/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (5005/2048) (1097/32768) (by norm_num) hx3
  have hc3r : (-1969505349/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297741741/400000000) := cos_encl2 _ (5005/2048) (isub (-1969505349/2500000000) (-297741741/400000000) (imul_py (-7662929541/10000000000) (-382931769/500000000) pt35.1 hd3.1 (by norm_num)) (imul_px (-43018371/2000000000) (43018371/2000000000) pt35.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6164775001/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (668145119/1000000000) := sin_encl2 _ (5005/2048) (iadd (6164775001/10000000000) (668145119/1000000000) (imul_nn (1284262579/2000000000) (401557081/625000000) pt35.2 hd3.1 (by norm_num)) (imul_nx (-128268947/5000000000) (128268947/5000000000) pt35.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1969505349/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-297741741/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6164775001/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (668145119/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-27943219/78125000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-408177129/1250000000) := imul_px (-27943219/78125000) (-408177129/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (540886507/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3033472403/10000000000) := imul_nn (540886507/2000000000) (3033472403/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (173768189/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (801909411/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1148631901/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2886235583/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp39 rp40 h1 h2
  have hx4r : (241908366015258171/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485965488290889429/25600000000000000) := imul_nn (241908366015258171/12800000000000000) (485965488290889429/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (51529/1048576) (139959/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (187/2048) (44215/1048576) (by norm_num) hx4
  have hc4r : (495552059/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9996791011/10000000000) := cos_encl2 _ (187/2048) (isub (495552059/500000000) (9996791011/10000000000) (imul_nn (9949489533/10000000000) (4979171329/5000000000) pt38.1 hd4.1 (by norm_num)) (imul_px (-38448353/10000000000) (38448353/10000000000) pt38.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (245548263/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (16646603/125000000) := sin_encl2 _ (187/2048) (iadd (245548263/5000000000) (16646603/125000000) (imul_nn (28468971/312500000) (455908847/5000000000) pt38.2 hd4.1 (by norm_num)) (imul_px (-209955273/5000000000) (209955273/5000000000) pt38.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (495552059/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9996791011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (245548263/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (16646603/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (876020169/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (369088189/1000000000) := imul_nn (876020169/2500000000) (369088189/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (34725753/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (98336589/2000000000) := imul_nn (34725753/2000000000) (98336589/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1925808527/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4492791301/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2470892567/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (52779977/156250000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp42 rp43 h1 h2
  have hx5r : (561693831439175283/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1128376920408171489/51200000000000000) := imul_nn (561693831439175283/25600000000000000) (1128376920408171489/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (810343/262144) (835993/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6431/2048) (12825/262144) (by norm_num) hx5
  have hc5r : (-39065241/39062500) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9987309579/10000000000) := cos_encl2 _ (6431/2048) (isub (-39065241/39062500) (-9987309579/10000000000) (imul_py (-4999994701/5000000000) (-9988021873/10000000000) pt41.1 hd5.1 (by norm_num)) (imul_px (-356147/5000000000) (356147/5000000000) pt41.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-474692487/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (80607/1600000) := sin_encl2 _ (6431/2048) (iadd (-474692487/10000000000) (80607/1600000) (imul_nn (14541919/10000000000) (909959/625000000) pt41.2 hd5.1 (by norm_num)) (imul_nx (-244617203/5000000000) (244617203/5000000000) pt41.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-39065241/39062500) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9987309579/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-474692487/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (80607/1600000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3145183469/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-597380103/2000000000) := imul_px (-3145183469/10000000000) (-597380103/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-149289021/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (7922063/500000000) := imul_px (-149289021/10000000000) (7922063/500000000) hp5 hs5 (by norm_num)
  have hS5 : (141286717/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (752945393/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1160801773/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (884089947/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp45 rp46 h1 h2
  have hx6r : (625324054760265229/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2512405127752826679/102400000000000000) := imul_nn (625324054760265229/25600000000000000) (2512405127752826679/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5847951/1048576) (5961841/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11533/2048) (56945/1048576) (by norm_num) hx6
  have hc6r : (7608528111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1034894467/1250000000) := cos_encl2 _ (11533/2048) (isub (7608528111/10000000000) (1034894467/1250000000) (imul_nn (793798051/1000000000) (7949703337/10000000000) pt44.1 hd6.1 (by norm_num)) (imul_nx (-329452399/10000000000) (329452399/10000000000) pt44.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1624551871/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-45006503/80000000) := sin_encl2 _ (11533/2048) (iadd (-1624551871/2500000000) (-45006503/80000000) (imul_py (-47394399/78125000) (-6057537287/10000000000) pt44.2 hd6.1 (by norm_num)) (imul_px (-107931103/2500000000) (107931103/2500000000) pt44.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (7608528111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1034894467/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1624551871/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-45006503/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (198466379/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1141984217/5000000000) := imul_nn (198466379/1000000000) (1141984217/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-896329363/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-366869483/2500000000) := imul_px (-896329363/5000000000) (-366869483/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (21528779/80000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (189492961/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (26447241/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (32326279/156250000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp48 rp49 h1 h2
  have hx7r : (679122642019978271/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3410694013758261561/128000000000000000) := imul_nn (679122642019978271/25600000000000000) (3410694013758261561/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1463271/1048576) (1587225/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2979/2048) (61977/1048576) (by norm_num) hx7
  have hc7r : (570353503/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (873261797/5000000000) := cos_encl2 _ (2979/2048) (isub (570353503/10000000000) (873261797/5000000000) (imul_nn (1157425911/10000000000) (579725593/5000000000) pt47.1 hd7.1 (by norm_num)) (imul_px (-73384051/1250000000) (73384051/1250000000) pt47.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (78773409/80000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1000108659/1000000000) := sin_encl2 _ (2979/2048) (iadd (78773409/80000000) (1000108659/1000000000) (imul_nn (19830413/20000000) (1986511243/2000000000) pt47.2 hd7.1 (by norm_num)) (imul_px (-548243/80000000) (548243/80000000) pt47.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (570353503/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (873261797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (78773409/80000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1000108659/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (16566483/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (431281153/10000000000) := imul_nn (16566483/1250000000) (431281153/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (35750809/156250000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2469637493/10000000000) := imul_nn (35750809/156250000) (2469637493/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2823629239/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4221140373/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (704249149/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4538519349/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp51 rp52 h1 h2
  have hx8r : (725725098045936449/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14578964648723576997/512000000000000000) := imul_nn (725725098045936449/25600000000000000) (14578964648723576997/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (421503/131072) (438017/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (6715/2048) (8257/131072) (by norm_num) hx8
  have hc8r : (-499608799/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9800181193/10000000000) := cos_encl2 _ (6715/2048) (isub (-499608799/500000000) (-9800181193/10000000000) (imul_py (-4953003273/5000000000) (-9886350627/10000000000) pt50.1 hd8.1 (by norm_num)) (imul_nx (-43084717/5000000000) (43084717/5000000000) pt50.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1991895473/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-741105503/10000000000) := sin_encl2 _ (6715/2048) (iadd (-1991895473/10000000000) (-741105503/10000000000) (imul_py (-1367857569/10000000000) (-1365143407/10000000000) pt50.2 hd8.1 (by norm_num)) (imul_nx (-39002369/625000000) (39002369/625000000) pt50.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-499608799/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9800181193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1991895473/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-741105503/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2241632469/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-32191141/156250000) := imul_px (-2241632469/10000000000) (-32191141/156250000) hp8 hc8 (by norm_num)
  have hi8 : (-446859381/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-155798143/10000000000) := imul_px (-446859381/10000000000) (-155798143/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (58199677/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2160907349/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (474027443/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2191360603/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp54 rp55 h1 h2
  have hx9r : (191707844372503529/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15404741511710485221/512000000000000000) := imul_nn (191707844372503529/6400000000000000) (15404741511710485221/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5055821/1048576) (5195443/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10011/2048) (69811/1048576) (by norm_num) hx9
  have hc9r : (272380233/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (601103563/2500000000) := cos_encl2 _ (10011/2048) (isub (272380233/2500000000) (601103563/2500000000) (imul_nn (1745029589/10000000000) (349781119/2000000000) pt53.1 hd9.1 (by norm_num)) (imul_nx (-655508657/10000000000) (655508657/10000000000) pt53.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1245289451/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2426905273/2500000000) := sin_encl2 _ (10011/2048) (iadd (-1245289451/1250000000) (-2426905273/2500000000) (imul_py (-4922939397/5000000000) (-4912028953/5000000000) pt53.2 hd9.1 (by norm_num)) (imul_px (-58218407/5000000000) (58218407/5000000000) pt53.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (272380233/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (601103563/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1245289451/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2426905273/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (13104889/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (61952353/1250000000) := imul_nn (13104889/625000000) (61952353/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-205351933/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1868230973/10000000000) := imul_px (-205351933/1000000000) (-1868230973/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (395837497/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2656526173/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (63323577/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2514490233/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1603025/8388608) := rpow_mid 10 (by norm_num) rp57 rp58 h1 h2
  have hx10r : (80360219745459539/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8071712043493755159/256000000000000000) := imul_nn (80360219745459539/2560000000000000) (8071712043493755159/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6561867/1048576) (6708149/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12959/2048) (73141/1048576) (by norm_num) hx10
  have hc10r : (4967411489/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5010558917/5000000000) := cos_encl2 _ (12959/2048) (isub (4967411489/5000000000) (5010558917/5000000000) (imul_nn (398632753/400000000) (9990121987/10000000000) pt56.1 hd10.1 (by norm_num)) (imul_px (-30995847/10000000000) (30995847/10000000000) pt56.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-126775597/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1141205657/10000000000) := sin_encl2 _ (12959/2048) (iadd (-126775597/5000000000) (1141205657/10000000000) (imul_nn (1385271/31250000) (444367743/10000000000) pt56.2 hd10.1 (by norm_num)) (imul_px (-348418957/5000000000) (348418957/5000000000) pt56.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4967411489/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (5010558917/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-126775597/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1141205657/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1766687469/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1914990237/10000000000) := imul_nn (1766687469/10000000000) (1914990237/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-9690497/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (218079233/10000000000) := imul_px (-9690497/2000000000) (218079233/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2558362463/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (457151641/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1340827/50000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1366284733/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1285738991/10000000000) (-127918123/2000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (3655848617/10000000000) (9354513929/2500000000) hT hI10 (by norm_num)
  have e3 := icmul (1766687469/1000000000) (1914990237/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (5009246079/2500000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (55928367471/10000000000) := iadd (5009246079/2500000000) (55928367471/10000000000) (iadd (1185054813/5000000000) (36778465101/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6975535153/2000000000) (62599417091/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-768535163/10000000000) (-1340827/200000000) hM hI10 (by norm_num)
  have f3 := icmul (-9690497/200000000) (218079233/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (6552784957/2000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (3990779819/625000000) := isub (6552784957/2000000000) (3990779819/625000000) (isub (6988943423/2000000000) (31683976127/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-107718201/2000000000) (-441671867/10000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-66347729/1000000000) (298623731/1000000000) hT hi10 (by norm_num)
  have hY := iadd (-240413659/2000000000) (2544565443/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2408491901/1000000000) (5244529903/2000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (-12266957/2000000000) (6813631/5000000000) hM hi10 (by norm_num)
  have hYI := isub (6017822937/2500000000) (262839843/100000000) v1 v2 (by norm_num)
  have hm := imul_py (-27/128) (-23/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-187719028473/1000000000) (-1860332641601/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (59643554687/10000000000) (7011/1024) hT h2s (by norm_num)
  have g1 := imul_py (-14379204273/400000000) (-5135353697/156250000) hw hr10 (by norm_num)
  have g2 := imul_px (-66347729/2000000000) (298623731/2000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-35981184547/1000000000) (-327169517953/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (10537152067/10000000000) (6555662379/5000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (-40937621749/10000000000) (2273863353/2500000000) hw hi10 (by norm_num)
  have hZI := isub (288339731/2000000000) (54048946507/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3941567387/2500000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (5380298897/1000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1963394679/1000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (26133619559/5000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3941567387/2500000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1963394679/1000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (23/32) (3/4) (7011/512) (1603025/8388608) (3941567387/2500000000) (1963394679/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (7011/512) ≤ t) (h4 : t ≤ (14053/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7011/512) ≤ t ∧ t ≤ (14053/1024) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2429827441449623577/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4870398664210700101/512000000000000000) := imul_nn (2429827441449623577/256000000000000000) (4870398664210700101/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3364027/1048576) (3386181/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (103/32) (11077/1048576) (by norm_num) hx2
  have hc2r : (-4989195593/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4980774733/5000000000) := cos_encl2 _ (103/32) (isub (-4989195593/5000000000) (-4980774733/5000000000) (imul_py (-2492562121/2500000000) (-1246211521/1250000000) pt59.1 hd2.1 (by norm_num)) (imul_nx (-4071351/5000000000) (4071351/5000000000) pt59.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-109516543/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133088181/2000000000) := sin_encl2 _ (103/32) (iadd (-109516543/1250000000) (-133088181/2000000000) (imul_py (-77080813/1000000000) (-770765119/10000000000) pt59.2 hd2.1 (by norm_num)) (imul_nx (-52662107/5000000000) (52662107/5000000000) pt59.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4989195593/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4980774733/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-109516543/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133088181/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1548968271/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3026435863/5000000000) := imul_px (-1548968271/2500000000) (-3026435863/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-108803207/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-404337543/10000000000) := imul_px (-108803207/2000000000) (-404337543/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (951031729/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1973564137/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-108803207/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-404337543/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3851185377922792479/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15438798492665442947/1024000000000000000) := imul_nn (3851185377922792479/256000000000000000) (15438798492665442947/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2597659/1048576) (2632933/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1277/512) (17637/1048576) (by norm_num) hx3
  have hc3r : (-8077682673/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1968413313/2500000000) := cos_encl2 _ (1277/512) (isub (-8077682673/10000000000) (-1968413313/2500000000) (imul_py (-997029013/1250000000) (-7975103821/10000000000) pt60.1 hd3.1 (by norm_num)) (imul_px (-101450569/10000000000) (101450569/10000000000) pt60.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92133553/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (385357519/625000000) := sin_encl2 _ (1277/512) (iadd (92133553/156250000) (385357519/625000000) (imul_nn (6030707249/10000000000) (6031560447/10000000000) pt60.2 hd3.1 (by norm_num)) (imul_nx (-134159857/10000000000) (134159857/10000000000) pt60.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8077682673/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1968413313/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92133553/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (385357519/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3795474489/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1787373243/5000000000) := imul_px (-3795474489/10000000000) (-1787373243/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2677113329/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (72427437/250000000) := imul_nn (2677113329/10000000000) (72427437/250000000) hp3 hs3 (by norm_num)
  have hS3 : (8652427/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (93095447/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1066548647/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2492759937/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4859654882902507269/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (974079732841516067/51200000000000000) := imul_nn (4859654882902507269/256000000000000000) (974079732841516067/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (69809/524288) (91983/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (79/512) (11087/524288) (by norm_num) hx4
  have hc4r : (2461622371/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9913697849/10000000000) := cos_encl2 _ (79/512) (isub (2461622371/2500000000) (9913697849/10000000000) (imul_nn (4939494491/5000000000) (9881198351/10000000000) pt61.1 hd4.1 (by norm_num)) (imul_px (-16249749/5000000000) (16249749/5000000000) pt61.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1327554553/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (218226141/1250000000) := sin_encl2 _ (79/512) (iadd (1327554553/10000000000) (218226141/1250000000) (imul_nn (61460401/400000000) (192106707/1250000000) pt61.2 hd4.1 (by norm_num)) (imul_px (-13059717/625000000) (13059717/625000000) pt61.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2461622371/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9913697849/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1327554553/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (218226141/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3635386629/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3822254789/10000000000) := imul_nn (3635386629/10000000000) (3822254789/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (122535399/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (673101743/10000000000) := imul_nn (122535399/2500000000) (673101743/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (227752441/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4194636577/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (262323889/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (39573271/125000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11283769204068933837/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2261743098344891447/102400000000000000) := imul_nn (11283769204068933837/512000000000000000) (2261743098344891447/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1671941/524288) (1697531/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6581/2048) (12795/524288) (by norm_num) hx5
  have hc5r : (-1998349757/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990754089/2000000000) := cos_encl2 _ (6581/2048) (isub (-1998349757/2000000000) (-1990754089/2000000000) (imul_py (-9974244733/10000000000) (-9971274497/10000000000) pt62.1 hd5.1 (by norm_num)) (imul_nx (-4376013/2500000000) (4376013/2500000000) pt62.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-960662843/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-236807913/5000000000) := sin_encl2 _ (6581/2048) (iadd (-960662843/10000000000) (-236807913/5000000000) (imul_py (-71724613/1000000000) (-717032539/10000000000) pt62.2 hd5.1 (by norm_num)) (imul_nx (-243416713/10000000000) (243416713/10000000000) pt62.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1998349757/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1990754089/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-960662843/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-236807913/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3304455153/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1565210399/5000000000) := imul_px (-3304455153/10000000000) (-1565210399/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-317708877/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-148950273/10000000000) := imul_px (-317708877/10000000000) (-148950273/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (339583903/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1064215779/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2305530013/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3016911407/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12562025638751345331/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5035919164214872817/204800000000000000) := imul_nn (12562025638751345331/512000000000000000) (5035919164214872817/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2980917/524288) (3009483/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (2925/512) (14283/524288) (by norm_num) hx6
  have hc6r : (8267217931/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1712899379/2000000000) := cos_encl2 _ (2925/512) (isub (8267217931/10000000000) (1712899379/2000000000) (imul_nn (8414295639/10000000000) (8417419187/10000000000) pt63.1 hd6.1 (by norm_num)) (imul_nx (-36769427/2500000000) (36769427/2500000000) pt63.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-35175713/62500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161483903/312500000) := sin_encl2 _ (2925/512) (iadd (-35175713/62500000) (-161483903/312500000) (imul_py (-2699400593/5000000000) (-539679779/1000000000) pt63.2 hd6.1 (by norm_num)) (imul_px (-114656447/5000000000) (114656447/5000000000) pt63.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8267217931/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1712899379/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-35175713/62500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-161483903/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (228067269/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (499750363/2000000000) := imul_nn (228067269/1000000000) (499750363/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-164204161/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-356387777/2500000000) := imul_px (-164204161/1000000000) (-356387777/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2620256593/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1781483797/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (663488403/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1591360299/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13642776055020251169/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6836468831171708703/256000000000000000) := imul_nn (13642776055020251169/512000000000000000) (6836468831171708703/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1586813/1048576) (1649027/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (395/256) (31107/1048576) (by norm_num) hx7
  have hc7r : (-18427197/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (57478447/1000000000) := cos_encl2 _ (395/256) (isub (-18427197/10000000000) (57478447/1000000000) (imul_nn (139058709/5000000000) (55647971/2000000000) pt64.1 hd7.1 (by norm_num)) (imul_px (-59308923/2000000000) (59308923/2000000000) pt64.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9983475491/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10004382629/10000000000) := sin_encl2 _ (395/256) (iadd (9983475491/10000000000) (10004382629/10000000000) (imul_nn (499586487/500000000) (499806419/500000000) pt64.2 hd7.1 (by norm_num)) (imul_px (-8254249/10000000000) (8254249/10000000000) pt64.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-18427197/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (57478447/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9983475491/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (10004382629/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-75557/156250000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (18854299/1250000000) := imul_px (-75557/156250000) (18854299/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (1232642843/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (328167567/1250000000) := imul_nn (1232642843/5000000000) (328167567/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (523084189/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1856900993/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3128774089/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (843340167/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14578964648710774911/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29222391985239256531/1024000000000000000) := imul_nn (14578964648710774911/512000000000000000) (29222391985239256531/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1751823/524288) (1785073/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (1727/512) (16625/524288) (by norm_num) hx8
  have hc8r : (-980607819/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655705073/10000000000) := cos_encl2 _ (1727/512) (isub (-980607819/1000000000) (-9655705073/10000000000) (imul_py (-4866669179/5000000000) (-1945688981/2000000000) pt65.1 hd8.1 (by norm_num)) (imul_nx (-9092479/1250000000) (9092479/1250000000) pt65.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2602573043/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1984137847/10000000000) := sin_encl2 _ (1727/512) (iadd (-2602573043/10000000000) (-1984137847/10000000000) (imul_py (-458786417/2000000000) (-458555761/2000000000) pt65.2 hd8.1 (by norm_num)) (imul_nx (-154320479/5000000000) (154320479/5000000000) pt65.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-980607819/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9655705073/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2602573043/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1984137847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2347584757/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2166146121/10000000000) := imul_px (-2347584757/10000000000) (-2166146121/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-124611709/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-111279613/2500000000) := imul_px (-124611709/2000000000) (-111279613/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (66959047/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (309531173/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (313214443/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3771582383/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3851185377924419031/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30877596985318420883/1024000000000000000) := imul_nn (3851185377924419031/128000000000000000) (30877596985318420883/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1298771/262144) (1316269/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10215/2048) (8749/262144) (by norm_num) hx9
  have hc9r : (599168001/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3040527949/10000000000) := cos_encl2 _ (10215/2048) (isub (599168001/2500000000) (3040527949/10000000000) (imul_nn (2717842719/10000000000) (1359678617/5000000000) pt66.1 hd9.1 (by norm_num)) (imul_nx (-64234143/2000000000) (64234143/2000000000) pt66.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-485695607/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9527036703/10000000000) := sin_encl2 _ (10215/2048) (iadd (-485695607/500000000) (-9527036703/10000000000) (imul_py (-9623154173/10000000000) (-961779467/1000000000) pt66.2 hd9.1 (by norm_num)) (imul_px (-90757967/10000000000) (90757967/10000000000) pt66.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (599168001/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3040527949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-485695607/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9527036703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (494022209/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (335642997/5000000000) := imul_nn (494022209/10000000000) (335642997/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1072315939/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-122737063/625000000) := imul_px (-1072315939/5000000000) (-122737063/625000000) hp9 hs9 (by norm_num)
  have hS9 : (761858397/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2218941859/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (180541833/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2892463/16000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp68 rp69 h1 h2
  have hx10r : (1614342408697469421/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16179114155928931857/512000000000000000) := imul_nn (1614342408697469421/51200000000000000) (16179114155928931857/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (119473/1048576) (192847/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (305/2048) (36687/1048576) (by norm_num) hx10
  have hc10r : (4915672283/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9941223307/10000000000) := cos_encl2 _ (305/2048) (isub (4915672283/5000000000) (9941223307/10000000000) (imul_nn (4941628753/5000000000) (9889310367/10000000000) pt67.1 hd10.1 (by norm_num)) (imul_px (-2595647/500000000) (2595647/500000000) pt67.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1136849/10000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (36595213/200000000) := sin_encl2 _ (305/2048) (iadd (1136849/10000000) (36595213/200000000) (imul_nn (1482850749/10000000000) (1483758901/10000000000) pt67.2 hd10.1 (by norm_num)) (imul_px (-346001749/10000000000) (346001749/10000000000) pt67.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4915672283/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9941223307/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1136849/10000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (36595213/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (939361247/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (204145669/1000000000) := imul_nn (939361247/5000000000) (204145669/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (54311589/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (23484139/625000000) := imul_nn (54311589/2500000000) (23484139/625000000) hp10 hs10 (by norm_num)
  have hS10 : (2640580891/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4260398549/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (289165011/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2183535599/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1331374547/10000000000) (-5941307/80000000) hM hS10 (by norm_num)
  have e2 := imul_nn (1979820207/2500000000) (14983020397/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (939361247/500000000) (204145669/100000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (25375131221/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (49637944319/10000000000) := iadd (25375131221/10000000000) (49637944319/10000000000) (iadd (6587906281/10000000000) (29223377419/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (36158423099/10000000000) (29234072661/5000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-5458839/80000000) (-81327659/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (54311589/250000000) (23484139/62500000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (32563616177/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (56978036637/10000000000) := isub (32563616177/10000000000) (56978036637/10000000000) (isub (36321078417/10000000000) (59150500197/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-39872201/625000000) (-528390701/10000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (118993297/400000000) (5156603209/10000000000) hT hi10 (by norm_num)
  have hY := iadd (2336877209/10000000000) (1157053127/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6431505569/2500000000) (28016202017/10000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-23484139/2000000000) (-61100537/10000000000) hM hi10 (by norm_num)
  have hYI := isub (25787122813/10000000000) (3516702839/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-115/512) (-99/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-942813534737/5000000000) (-1877014503479/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6418762207/1250000000) (12008178711/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-384942599583/10000000000) (-14105557477/400000000) hw hr10 (by norm_num)
  have g2 := imul_nn (1115562159/10000000000) (141000869/625000000) hwi hi10 (by norm_num)
  have hZ := iadd (-23989189839/625000000) (-350382923021/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (9647258353/10000000000) (12257088383/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-70851725123/10000000000) (-40777456103/10000000000) hw hi10 (by norm_num)
  have hZI := isub (6303089307/1250000000) (41554406753/5000000000) g3 g4 (by norm_num)
  have hPR2 : (19862466321/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (5693706003/1250000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9458505387/5000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (44777048677/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (19862466321/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9458505387/5000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (11/16) (23/32) (14053/1024) (1722623/8388608) (19862466321/10000000000) (9458505387/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (14053/1024) ≤ t) (h4 : t ≤ (3521/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14053/1024) ≤ t ∧ t ≤ (3521/256) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4870398664197911871/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1220285611377348257/128000000000000000) := imul_nn (4870398664197911871/512000000000000000) (1220285611377348257/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (423257/131072) (426023/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6635/2048) (1383/131072) (by norm_num) hx2
  have hc2r : (-1992441633/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9940974191/10000000000) := cos_encl2 _ (6635/2048) (isub (-1992441633/2000000000) (-9940974191/10000000000) (imul_py (-2487967043/2500000000) (-1243914273/1250000000) pt70.1 hd2.1 (by norm_num)) (imul_nx (-10339993/10000000000) (10339993/10000000000) pt70.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-542482897/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-87489791/1000000000) := sin_encl2 _ (6635/2048) (iadd (-542482897/5000000000) (-87489791/1000000000) (imul_py (-122494891/1250000000) (-15311009/156250000) pt70.2 hd2.1 (by norm_num)) (imul_nx (-52503333/5000000000) (52503333/5000000000) pt70.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1992441633/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9940974191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-542482897/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-87489791/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-247432983/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1208073941/2000000000) := imul_px (-247432983/400000000) (-1208073941/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-336843397/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-106321709/2000000000) := imul_px (-336843397/5000000000) (-106321709/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (152567017/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (791926059/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-336843397/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-106321709/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7719399246319926217/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3868213868403545479/256000000000000000) := imul_nn (7719399246319926217/512000000000000000) (3868213868403545479/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2632533/1048576) (2667691/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (647/256) (17579/1048576) (by norm_num) hx3
  have hc3r : (-826868783/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-252321723/312500000) := cos_encl2 _ (647/256) (isub (-826868783/1000000000) (-252321723/312500000) (imul_py (-102150821/125000000) (-4085458643/5000000000) pt71.1 hd3.1 (by norm_num)) (imul_px (-1932443/200000000) (1932443/200000000) pt71.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (225025487/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2950225293/5000000000) := sin_encl2 _ (647/256) (iadd (225025487/400000000) (2950225293/5000000000) (imul_nn (5762638921/10000000000) (144086221/250000000) pt71.2 hd3.1 (by norm_num)) (imul_nx (-68500873/5000000000) (68500873/5000000000) pt71.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-826868783/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-252321723/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (225025487/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2950225293/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1942611203/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-916460163/2500000000) := imul_px (-1942611203/5000000000) (-916460163/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1277058189/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2772454747/10000000000) := imul_nn (1277058189/5000000000) (2772454747/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-71046981/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (293789643/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (117526849/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1120423101/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9740797328402358387/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (244057122275313319/12800000000000000) := imul_nn (9740797328402358387/512000000000000000) (244057122275313319/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (45919/262144) (56993/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (201/1024) (5537/262144) (by norm_num) hx4
  have hc4r : (976458851/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4924582591/5000000000) := cos_encl2 _ (201/1024) (isub (976458851/1000000000) (4924582591/5000000000) (imul_nn (4902891459/5000000000) (4903985387/5000000000) pt72.1 hd4.1 (by norm_num)) (imul_px (-5149301/1250000000) (5149301/1250000000) pt72.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (108919453/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (431494761/2000000000) := sin_encl2 _ (201/1024) (iadd (108919453/625000000) (431494761/2000000000) (imul_nn (1949874999/10000000000) (975155027/5000000000) pt72.2 hd4.1 (by norm_num)) (imul_px (-207163751/10000000000) (207163751/10000000000) pt72.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (976458851/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4924582591/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (108919453/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (431494761/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3605148267/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3797374033/10000000000) := imul_nn (3605148267/10000000000) (3797374033/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (643420091/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (415910123/5000000000) := imul_nn (643420091/10000000000) (415910123/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1767050643/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1022790919/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (100953987/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (192041653/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22617430983423295851/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (566683088968359979/25600000000000000) := imul_nn (22617430983423295851/1024000000000000000) (566683088968359979/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3395055/1048576) (3446289/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6681/2048) (25617/1048576) (by norm_num) hx5
  have hc5r : (-9956744031/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-309218483/312500000) := cos_encl2 _ (6681/2048) (isub (-9956744031/10000000000) (-309218483/312500000) (imul_py (-9927349/10000000) (-9924386487/10000000000) pt73.1 hd5.1 (by norm_num)) (imul_nx (-29395031/10000000000) (29395031/10000000000) pt73.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-361437327/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-96033451/1000000000) := sin_encl2 _ (6681/2048) (iadd (-361437327/2500000000) (-96033451/1000000000) (imul_py (-601610721/5000000000) (-150357797/1250000000) pt73.2 hd5.1 (by norm_num)) (imul_nx (-121263933/5000000000) (121263933/5000000000) pt73.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9956744031/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-309218483/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-361437327/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-96033451/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3292878437/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1555967521/5000000000) := imul_px (-3292878437/10000000000) (-1555967521/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-59766987/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-302021343/10000000000) := imul_px (-59766987/1250000000) (-302021343/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (241222849/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (489614317/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2045713779/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (554129021/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25179595821048731413/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1261757018231023069/51200000000000000) := imul_nn (25179595821048731413/1024000000000000000) (1261757018231023069/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6018711/1048576) (6075753/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11811/2048) (28521/1048576) (by norm_num) hx6
  have hc6r : (4280040837/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4415876961/5000000000) := cos_encl2 _ (11811/2048) (isub (4280040837/5000000000) (4415876961/5000000000) (imul_nn (8694309133/10000000000) (8697526463/10000000000) pt74.1 hd6.1 (by norm_num)) (imul_nx (-134227459/10000000000) (134227459/10000000000) pt74.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-323215611/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-469648329/1000000000) := sin_encl2 _ (11811/2048) (iadd (-323215611/625000000) (-469648329/1000000000) (imul_py (-616859909/1250000000) (-2466526897/5000000000) pt74.2 hd6.1 (by norm_num)) (imul_px (-29571313/1250000000) (29571313/1250000000) pt74.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4280040837/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4415876961/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-323215611/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-469648329/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (590366211/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (16104537/62500000) := imul_nn (590366211/2500000000) (16104537/62500000) hp6 hc6 (by norm_num)
  have hi6 : (-1508806609/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-323904041/2500000000) := imul_px (-1508806609/10000000000) (-323904041/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2602687693/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1777977277/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (53690717/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1475028941/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27345875324661188087/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1712887408706723571/64000000000000000) := imul_nn (27345875324661188087/1024000000000000000) (1712887408706723571/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (412089/262144) (427591/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (205/128) (7751/262144) (by norm_num) hx7
  have hc7r : (-603150457/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373171/312500000) := cos_encl2 _ (205/128) (isub (-603150457/10000000000) (-373171/312500000) (imul_py (-153806599/5000000000) (-307478731/10000000000) pt75.1 hd7.1 (by norm_num)) (imul_px (-295537259/10000000000) (295537259/10000000000) pt75.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9981802983/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (39079543/39062500) := sin_encl2 _ (205/128) (iadd (9981802983/10000000000) (39079543/39062500) (imul_nn (2497724601/2500000000) (9995267587/10000000000) pt75.2 hd7.1 (by norm_num)) (imul_nx (-9095421/10000000000) (9095421/10000000000) pt75.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-603150457/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-373171/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9981802983/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (39079543/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-158278167/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1474393/5000000000) := imul_px (-158278167/10000000000) (-1474393/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1232436341/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2625335387/10000000000) := imul_nn (1232436341/5000000000) (2625335387/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1222204763/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (444125721/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (750444963/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (512545541/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29222391985213595753/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7321713668257839767/256000000000000000) := imul_nn (29222391985213595753/1024000000000000000) (7321713668257839767/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (892433/262144) (909039/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7037/2048) (8303/262144) (by norm_num) hx8
  have hc8r : (-4830779563/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9472922319/10000000000) := cos_encl2 _ (7037/2048) (isub (-4830779563/5000000000) (-9472922319/10000000000) (imul_py (-2392410201/2500000000) (-9564840641/10000000000) pt76.1 hd8.1 (by norm_num)) (imul_nx (-45959161/5000000000) (45959161/5000000000) pt76.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1602583633/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-324688107/1250000000) := sin_encl2 _ (7037/2048) (iadd (-1602583633/5000000000) (-324688107/1250000000) (imul_py (-90689497/312500000) (-1450304109/5000000000) pt76.2 hd8.1 (by norm_num)) (imul_nx (-151551681/5000000000) (151551681/5000000000) pt76.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4830779563/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9472922319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1602583633/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-324688107/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2312986751/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2125140917/10000000000) := imul_px (-2312986751/10000000000) (-2125140917/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-383660097/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-58272027/1000000000) := imul_px (-383660097/5000000000) (-58272027/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (5256911/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1427864851/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1117229829/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1758822029/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7719399246323186513/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7736427736803967831/256000000000000000) := imul_nn (7719399246323186513/256000000000000000) (7736427736803967831/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5264599/1048576) (5334825/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10351/2048) (35113/1048576) (by norm_num) hx9
  have hc9r : (3034560623/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (916855791/2500000000) := cos_encl2 _ (10351/2048) (isub (3034560623/10000000000) (916855791/2500000000) (imul_nn (418756529/1250000000) (670386311/2000000000) pt77.1 hd9.1 (by norm_num)) (imul_nx (-315491609/10000000000) (315491609/10000000000) pt77.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9533738309/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4651983979/5000000000) := sin_encl2 _ (10351/2048) (iadd (-9533738309/10000000000) (-4651983979/5000000000) (imul_py (-9421494301/10000000000) (-4708105983/5000000000) pt77.2 hd9.1 (by norm_num)) (imul_px (-14030501/1250000000) (14030501/1250000000) pt77.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3034560623/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (916855791/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9533738309/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4651983979/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (625509181/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (202422889/2500000000) := imul_nn (625509181/10000000000) (202422889/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-420970641/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-9589061/50000000) := imul_px (-420970641/2000000000) (-9589061/50000000) hp9 hs9 (by norm_num)
  have hS9 : (189232989/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2237556407/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (129606453/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (799915929/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp68 rp69 h1 h2
  have hx10r : (3235822831183217483/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4053701056217588349/128000000000000000) := imul_nn (3235822831183217483/102400000000000000) (4053701056217588349/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (48203/262144) (66485/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (7/32) (9141/262144) (by norm_num) hx10
  have hc10r : (484004421/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9837366301/10000000000) := cos_encl2 _ (7/32) (isub (484004421/500000000) (9837366301/10000000000) (imul_nn (4877879991/5000000000) (9761694739/10000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-37835781/5000000000) (37835781/5000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (457096183/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2510487549/10000000000) := sin_encl2 _ (7/32) (iadd (457096183/2500000000) (2510487549/10000000000) (imul_nn (216877647/1000000000) (2170095811/10000000000) pt78.2 hd10.1 (by norm_num)) (imul_px (-170195869/5000000000) (170195869/5000000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (484004421/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9837366301/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (457096183/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2510487549/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (924909087/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2020129377/10000000000) := imul_nn (924909087/5000000000) (2020129377/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (349395497/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (515535307/10000000000) := imul_nn (349395497/10000000000) (515535307/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (260675013/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (532210723/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (9580039/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (423073433/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp80 rp81 h1 h2
  have hx11r : (16848811134311170001/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8442989255526205023/256000000000000000) := imul_nn (16848811134311170001/512000000000000000) (8442989255526205023/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (782187/524288) (820373/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1565/1024) (19093/524288) (by norm_num) hx11
  have hc11r : (242037/40000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (788474033/10000000000) := cos_encl2 _ (1565/1024) (isub (242037/40000000) (788474033/10000000000) (imul_nn (212175427/5000000000) (424632429/10000000000) pt79.1 hd11.1 (by norm_num)) (imul_px (-90960401/2500000000) (90960401/2500000000) pt79.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4984445721/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10006444141/10000000000) := sin_encl2 _ (1565/1024) (iadd (4984445721/5000000000) (10006444141/10000000000) (imul_nn (1996871057/2000000000) (4995490149/5000000000) pt79.2 hd11.1 (by norm_num)) (imul_px (-15463843/10000000000) (15463843/10000000000) pt79.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (242037/40000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (788474033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4984445721/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (10006444141/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (10797431/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (151645757/10000000000) := imul_nn (10797431/10000000000) (151645757/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (444718869/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1924520941/10000000000) := imul_nn (444718869/2500000000) (1924520941/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2617547561/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4409331541/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1128938713/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2019944053/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1377916107/10000000000) (-736185251/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (3098628073/1000000000) (55564242271/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (118771741/10000000000) (1668103327/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (7431784091/2500000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (56496160347/10000000000) := iadd (7431784091/2500000000) (56496160347/10000000000) (iadd (29608364623/10000000000) (2741402851/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8980565399/2500000000) (60645532641/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-631232517/5000000000) (-317514013/5000000000) hM hI11 (by norm_num)
  have f3 := icmul (4891907559/2500000000) (21169730351/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (15387559271/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (42340367439/10000000000) := isub (15387559271/10000000000) (42340367439/10000000000) (isub (18278644811/5000000000) (2476319907/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-473893/100000000) (-3036777/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (24412633851/10000000000) (26469680599/10000000000) hT hi11 (by norm_num)
  have hY := iadd (24365244551/10000000000) (13233321911/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (74089989/5000000000) (83428861/400000000) hT hr11 (by norm_num)
  have v2 := imul_py (-120282559/2000000000) (-500308727/10000000000) hM hi11 (by norm_num)
  have hYI := isub (129697741/2000000000) (33589179/125000000) v1 v2 (by norm_num)
  have hm := imul_py (-115/512) (-99/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-7398224473/39062500) (-1885314569473/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (25731811523/5000000000) (15043334961/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-28720879377/10000000000) (-2035655397/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (4577368847/5000000000) (5790242631/5000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-19566141683/10000000000) (1908965973/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (55567491/10000000000) (7128931/78125000) hwi hr11 (by norm_num)
  have g4 := imul_py (-91123442717/2500000000) (-167686992609/5000000000) hw hi11 (by norm_num)
  have hZI := isub (335429552709/10000000000) (91351568509/2500000000) g3 g4 (by norm_num)
  have hPR2 : (8172793053/5000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (4438584739/1000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8292562543/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (11196088109/2500000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8172793053/5000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8292562543/5000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (11/16) (23/32) (3521/256) (3226731/16777216) (8172793053/5000000000) (8292562543/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (7011/512) ≤ t) (h4 : t ≤ (14053/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7011/512) ≤ t ∧ t ≤ (14053/1024) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp33 rp34 h1 h2
  have hx2r : (2429827441449623577/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4870398664210700101/512000000000000000) := imul_nn (2429827441449623577/256000000000000000) (4870398664210700101/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3364027/1048576) (3386181/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (103/32) (11077/1048576) (by norm_num) hx2
  have hc2r : (-4989195593/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4980774733/5000000000) := cos_encl2 _ (103/32) (isub (-4989195593/5000000000) (-4980774733/5000000000) (imul_py (-2492562121/2500000000) (-1246211521/1250000000) pt59.1 hd2.1 (by norm_num)) (imul_nx (-4071351/5000000000) (4071351/5000000000) pt59.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-109516543/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133088181/2000000000) := sin_encl2 _ (103/32) (iadd (-109516543/1250000000) (-133088181/2000000000) (imul_py (-77080813/1000000000) (-770765119/10000000000) pt59.2 hd2.1 (by norm_num)) (imul_nx (-52662107/5000000000) (52662107/5000000000) pt59.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4989195593/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4980774733/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-109516543/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133088181/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3031554063/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2961585687/5000000000) := imul_px (-3031554063/5000000000) (-2961585687/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-266179439/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-395673437/10000000000) := imul_px (-266179439/5000000000) (-395673437/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1968445937/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2038414313/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-266179439/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-395673437/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp36 rp37 h1 h2
  have hx3r : (3851185377922792479/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15438798492665442947/1024000000000000000) := imul_nn (3851185377922792479/256000000000000000) (15438798492665442947/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2597659/1048576) (2632933/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1277/512) (17637/1048576) (by norm_num) hx3
  have hc3r : (-8077682673/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1968413313/2500000000) := cos_encl2 _ (1277/512) (isub (-8077682673/10000000000) (-1968413313/2500000000) (imul_py (-997029013/1250000000) (-7975103821/10000000000) pt60.1 hd3.1 (by norm_num)) (imul_px (-101450569/10000000000) (101450569/10000000000) pt60.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92133553/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (385357519/625000000) := sin_encl2 _ (1277/512) (iadd (92133553/156250000) (385357519/625000000) (imul_nn (6030707249/10000000000) (6031560447/10000000000) pt60.2 hd3.1 (by norm_num)) (imul_nx (-134159857/10000000000) (134159857/10000000000) pt60.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8077682673/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1968413313/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92133553/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (385357519/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-458422631/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-215881399/625000000) := imul_px (-458422631/1250000000) (-215881399/625000000) hp3 hc3 (by norm_num)
  have hi3 : (646690861/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2799323359/10000000000) := imul_nn (646690861/2500000000) (2799323359/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (134755413/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (311363121/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1027202283/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1201824961/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp39 rp40 h1 h2
  have hx4r : (4859654882902507269/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (974079732841516067/51200000000000000) := imul_nn (4859654882902507269/256000000000000000) (974079732841516067/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (69809/524288) (91983/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (79/512) (11087/524288) (by norm_num) hx4
  have hc4r : (2461622371/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9913697849/10000000000) := cos_encl2 _ (79/512) (isub (2461622371/2500000000) (9913697849/10000000000) (imul_nn (4939494491/5000000000) (9881198351/10000000000) pt61.1 hd4.1 (by norm_num)) (imul_px (-16249749/5000000000) (16249749/5000000000) pt61.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1327554553/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (218226141/1250000000) := sin_encl2 _ (79/512) (iadd (1327554553/10000000000) (218226141/1250000000) (imul_nn (61460401/400000000) (192106707/1250000000) pt61.2 hd4.1 (by norm_num)) (imul_px (-13059717/625000000) (13059717/625000000) pt61.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2461622371/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9913697849/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1327554553/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (218226141/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (696251643/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (183010167/500000000) := imul_nn (696251643/2000000000) (183010167/500000000) hp4 hc4 (by norm_num)
  have hi4 : (469361207/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (64456437/1000000000) := imul_nn (469361207/10000000000) (64456437/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (3750769041/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2141464791/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2523765773/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (762053573/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp42 rp43 h1 h2
  have hx5r : (11283769204068933837/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2261743098344891447/102400000000000000) := imul_nn (11283769204068933837/512000000000000000) (2261743098344891447/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1671941/524288) (1697531/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6581/2048) (12795/524288) (by norm_num) hx5
  have hc5r : (-1998349757/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990754089/2000000000) := cos_encl2 _ (6581/2048) (isub (-1998349757/2000000000) (-1990754089/2000000000) (imul_py (-9974244733/10000000000) (-9971274497/10000000000) pt62.1 hd5.1 (by norm_num)) (imul_nx (-4376013/2500000000) (4376013/2500000000) pt62.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-960662843/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-236807913/5000000000) := sin_encl2 _ (6581/2048) (iadd (-960662843/10000000000) (-236807913/5000000000) (imul_py (-71724613/1000000000) (-717032539/10000000000) pt62.2 hd5.1 (by norm_num)) (imul_nx (-243416713/10000000000) (243416713/10000000000) pt62.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1998349757/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1990754089/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-960662843/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-236807913/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-785591953/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-148843499/500000000) := imul_px (-785591953/2500000000) (-148843499/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-30212489/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-141644087/10000000000) := imul_px (-30212489/1000000000) (-141644087/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (608401229/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (653029801/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2221640883/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (581314041/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp45 rp46 h1 h2
  have hx6r : (12562025638751345331/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5035919164214872817/204800000000000000) := imul_nn (12562025638751345331/512000000000000000) (5035919164214872817/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2980917/524288) (3009483/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (2925/512) (14283/524288) (by norm_num) hx6
  have hc6r : (8267217931/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1712899379/2000000000) := cos_encl2 _ (2925/512) (isub (8267217931/10000000000) (1712899379/2000000000) (imul_nn (8414295639/10000000000) (8417419187/10000000000) pt63.1 hd6.1 (by norm_num)) (imul_nx (-36769427/2500000000) (36769427/2500000000) pt63.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-35175713/62500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161483903/312500000) := sin_encl2 _ (2925/512) (iadd (-35175713/62500000) (-161483903/312500000) (imul_py (-2699400593/5000000000) (-539679779/1000000000) pt63.2 hd6.1 (by norm_num)) (imul_px (-114656447/5000000000) (114656447/5000000000) pt63.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8267217931/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1712899379/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-35175713/62500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-161483903/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2156481231/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1181342711/5000000000) := imul_nn (2156481231/10000000000) (1181342711/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-194078287/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-134792433/1000000000) := imul_px (-194078287/1250000000) (-134792433/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (138244123/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (57324141/156250000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (669014587/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (12469167/80000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp48 rp49 h1 h2
  have hx7r : (13642776055020251169/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6836468831171708703/256000000000000000) := imul_nn (13642776055020251169/512000000000000000) (6836468831171708703/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1586813/1048576) (1649027/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (395/256) (31107/1048576) (by norm_num) hx7
  have hc7r : (-18427197/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (57478447/1000000000) := cos_encl2 _ (395/256) (isub (-18427197/10000000000) (57478447/1000000000) (imul_nn (139058709/5000000000) (55647971/2000000000) pt64.1 hd7.1 (by norm_num)) (imul_px (-59308923/2000000000) (59308923/2000000000) pt64.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9983475491/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10004382629/10000000000) := sin_encl2 _ (395/256) (iadd (9983475491/10000000000) (10004382629/10000000000) (imul_nn (499586487/500000000) (499806419/500000000) pt64.2 hd7.1 (by norm_num)) (imul_px (-8254249/10000000000) (8254249/10000000000) pt64.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-18427197/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (57478447/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9983475491/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (10004382629/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1137589/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (70967753/5000000000) := imul_px (-1137589/2500000000) (70967753/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2319839561/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1235225703/5000000000) := imul_nn (2319839561/10000000000) (1235225703/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (345041513/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (381068053/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (747213537/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4029097281/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp51 rp52 h1 h2
  have hx8r : (14578964648710774911/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29222391985239256531/1024000000000000000) := imul_nn (14578964648710774911/512000000000000000) (29222391985239256531/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1751823/524288) (1785073/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (1727/512) (16625/524288) (by norm_num) hx8
  have hc8r : (-980607819/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655705073/10000000000) := cos_encl2 _ (1727/512) (isub (-980607819/1000000000) (-9655705073/10000000000) (imul_py (-4866669179/5000000000) (-1945688981/2000000000) pt65.1 hd8.1 (by norm_num)) (imul_nx (-9092479/1250000000) (9092479/1250000000) pt65.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2602573043/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1984137847/10000000000) := sin_encl2 _ (1727/512) (iadd (-2602573043/10000000000) (-1984137847/10000000000) (imul_py (-458786417/2000000000) (-458555761/2000000000) pt65.2 hd8.1 (by norm_num)) (imul_nx (-154320479/5000000000) (154320479/5000000000) pt65.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-980607819/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9655705073/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2602573043/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1984137847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2199883519/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-50746517/250000000) := imul_px (-2199883519/10000000000) (-50746517/250000000) hp8 hc8 (by norm_num)
  have hi8 : (-145964509/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-20855667/500000000) := imul_px (-145964509/2500000000) (-20855667/500000000) hp8 hs8 (by norm_num)
  have hS8 : (112089717/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (35616397/200000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (150312257/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3611983941/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp54 rp55 h1 h2
  have hx9r : (3851185377924419031/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30877596985318420883/1024000000000000000) := imul_nn (3851185377924419031/128000000000000000) (30877596985318420883/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1298771/262144) (1316269/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10215/2048) (8749/262144) (by norm_num) hx9
  have hc9r : (599168001/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3040527949/10000000000) := cos_encl2 _ (10215/2048) (isub (599168001/2500000000) (3040527949/10000000000) (imul_nn (2717842719/10000000000) (1359678617/5000000000) pt66.1 hd9.1 (by norm_num)) (imul_nx (-64234143/2000000000) (64234143/2000000000) pt66.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-485695607/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9527036703/10000000000) := sin_encl2 _ (10215/2048) (iadd (-485695607/500000000) (-9527036703/10000000000) (imul_py (-9623154173/10000000000) (-961779467/1000000000) pt66.2 hd9.1 (by norm_num)) (imul_px (-90757967/10000000000) (90757967/10000000000) pt66.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (599168001/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3040527949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-485695607/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9527036703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (461239353/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (156685031/2500000000) := imul_nn (461239353/10000000000) (156685031/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1001158121/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1833477521/10000000000) := imul_px (-1001158121/5000000000) (-1833477521/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (510843969/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1203779987/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (40267987/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (88925321/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-677126243/10000000000) (-7981937/312500000) hM hS9 (by norm_num)
  have e2 := imul_nn (1378510043/2500000000) (24407569063/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (4151154177/10000000000) (1410165279/2500000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (4494034053/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (5958561639/2000000000) := iadd (4494034053/5000000000) (5958561639/2000000000) (iadd (4836913929/10000000000) (24152147079/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1748792513/1250000000) (16520234529/5000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-500204931/10000000000) (-100669967/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-9010423089/5000000000) (-16501297689/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (382403847/125000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (51561520167/10000000000) := isub (382403847/125000000) (51561520167/10000000000) (isub (14091010071/10000000000) (33540673989/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-8813533/500000000) (-57654919/5000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-343488161/125000000) (-25106466601/10000000000) hT hi9 (by norm_num)
  have hY := iadd (-1382766177/500000000) (-25221776439/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3157958109/5000000000) (8601151331/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (22918469/500000000) (140787861/2500000000) hM hi9 (by norm_num)
  have hYI := isub (2876382387/5000000000) (8142781951/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-27/128) (-23/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-471372587681/2500000000) (-1876877784729/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (11981689453/2000000000) (68618164063/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-59085622811/5000000000) (-21642247377/2500000000) hw hr9 (by norm_num)
  have g2 := imul_px (-343488161/250000000) (-10984079137/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-65955386031/5000000000) (-19510613729/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (552642669/2000000000) (2150287833/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (86030330699/2500000000) (377534795339/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-187385790997/5000000000) (-33982074713/1000000000) g3 g4 (by norm_num)
  have hPR2 : (20377560287/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (42717200811/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (23050809543/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (45538649381/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (20377560287/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (23050809543/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (23/32) (3/4) (14053/1024) (1729133/8388608) (20377560287/10000000000) (23050809543/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

end RB2_G4x_c52
end EM

#print axioms EM.RB2_G4x_c52.tile0
#print axioms EM.RB2_G4x_c52.tile1
#print axioms EM.RB2_G4x_c52.tile2
#print axioms EM.RB2_G4x_c52.tile3
#print axioms EM.RB2_G4x_c52.tile4
#print axioms EM.RB2_G4x_c52.tile5
