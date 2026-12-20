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
namespace RB2_G4x_c55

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

theorem pt0 : ((-2475489161/2500000000) ≤ Real.cos (6721/2048) ∧ Real.cos (6721/2048) ≤ (-9901956643/10000000000)) ∧ ((-1396873161/10000000000) ≤ Real.sin (6721/2048) ∧ Real.sin (6721/2048) ≤ (-34921829/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 44 64 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2632725/4194304) :=
  rpow_hi 2 (by norm_num) (43/64) 43 64 (2632725/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-2134125387/2500000000) ≤ Real.cos (83/32) ∧ Real.cos (83/32) ≤ (-8536501547/10000000000)) ∧ ((5208468233/10000000000) ≤ Real.sin (83/32) ∧ Real.sin (83/32) ≤ (2604234117/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 44 64 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (8019627/16777216) :=
  rpow_hi 3 (by norm_num) (43/64) 43 64 (8019627/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9609798363/10000000000) ≤ Real.cos (287/1024) ∧ Real.cos (287/1024) ≤ (2402449591/2500000000)) ∧ ((691546067/2500000000) ≤ Real.sin (287/1024) ∧ Real.sin (287/1024) ≤ (2766184269/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 44 64 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (6610145/16777216) :=
  rpow_hi 4 (by norm_num) (43/64) 43 64 (6610145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-976379007/1000000000) ≤ Real.cos (215/64) ∧ Real.cos (215/64) ≤ (-9763790069/10000000000)) ∧ ((-1080324429/5000000000) ≤ Real.sin (215/64) ∧ Real.sin (215/64) ≤ (-2160648857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 44 64 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2844917/8388608) :=
  rpow_hi 5 (by norm_num) (43/64) 43 64 (2844917/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1147545471/1250000000) ≤ Real.cos (12033/2048) ∧ Real.cos (12033/2048) ≤ (9180363769/10000000000)) ∧ ((-1982480837/5000000000) ≤ Real.sin (12033/2048) ∧ Real.sin (12033/2048) ≤ (-3964961673/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 44 64 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (1258461/4194304) :=
  rpow_hi 6 (by norm_num) (43/64) 43 64 (1258461/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-185475369/1250000000) ≤ Real.cos (1761/1024) ∧ Real.cos (1761/1024) ≤ (-1483802951/10000000000)) ∧ ((9889303757/10000000000) ≤ Real.sin (1761/1024) ∧ Real.sin (1761/1024) ≤ (4944651879/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 44 64 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (4538579/16777216) :=
  rpow_hi 7 (by norm_num) (43/64) 43 64 (4538579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-456458991/500000000) ≤ Real.cos (7295/2048) ∧ Real.cos (7295/2048) ≤ (-9129179819/10000000000)) ∧ ((-4081430611/10000000000) ≤ Real.sin (7295/2048) ∧ Real.sin (7295/2048) ≤ (-408143061/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 44 64 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 8 (by norm_num) (43/64) 43 64 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1143592933/2500000000) ≤ Real.cos (83/16) ∧ Real.cos (83/16) ≤ (4574371733/10000000000)) ∧ ((-8892419427/10000000000) ≤ Real.sin (83/16) ∧ Real.sin (83/16) ≤ (-4446209713/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 44 64 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (1916719/8388608) :=
  rpow_hi 9 (by norm_num) (43/64) 43 64 (1916719/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9364598123/10000000000) ≤ Real.cos (367/1024) ∧ Real.cos (367/1024) ≤ (2341149531/2500000000)) ∧ ((219234303/625000000) ≤ Real.sin (367/1024) ∧ Real.sin (367/1024) ≤ (3507748849/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 44 64 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (3571455/16777216) :=
  rpow_hi 10 (by norm_num) (43/64) 43 64 (3571455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-102363901/1000000000) ≤ Real.cos (3427/2048) ∧ Real.cos (3427/2048) ≤ (-1023639009/10000000000)) ∧ ((9947470189/10000000000) ≤ Real.sin (3427/2048) ∧ Real.sin (3427/2048) ≤ (994747019/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (11/16) 44 64 (1613363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (3349921/16777216) :=
  rpow_hi 11 (by norm_num) (43/64) 43 64 (3349921/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9644164149/10000000000) ≤ Real.cos (2943/1024) ∧ Real.cos (2943/1024) ≤ (-2411041037/2500000000)) ∧ ((2643879321/10000000000) ≤ Real.sin (2943/1024) ∧ Real.sin (2943/1024) ≤ (1321939661/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (11/16) 44 64 (1519681/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (197481/1048576) :=
  rpow_hi 12 (by norm_num) (43/64) 43 64 (197481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-3348754753/5000000000) ≤ Real.cos (2037/512) ∧ Real.cos (2037/512) ≤ (-1339501901/2000000000)) ∧ ((-7425857959/10000000000) ≤ Real.sin (2037/512) ∧ Real.sin (2037/512) ≤ (-3712928979/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (11/16) 44 64 (1438313/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (748565/4194304) :=
  rpow_hi 13 (by norm_num) (43/64) 43 64 (748565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((712666387/2500000000) ≤ Real.cos (10243/2048) ∧ Real.cos (10243/2048) ≤ (2850665549/10000000000)) ∧ ((-9585077253/10000000000) ≤ Real.sin (10243/2048) ∧ Real.sin (10243/2048) ≤ (-2396269313/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (11/16) 44 64 (2733735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2848823/16777216) :=
  rpow_hi 14 (by norm_num) (43/64) 43 64 (2848823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9878922679/10000000000) ≤ Real.cos (6753/2048) ∧ Real.cos (6753/2048) ≤ (-4939461339/5000000000)) ∧ ((-193926803/1250000000) ≤ Real.sin (6753/2048) ∧ Real.sin (6753/2048) ≤ (-1551414423/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (41/64) 41 64 (10761491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 40 64 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-8663544489/10000000000) ≤ Real.cos (5363/2048) ∧ Real.cos (5363/2048) ≤ (-1082943061/1250000000)) ∧ ((998859287/2000000000) ≤ Real.sin (5363/2048) ∧ Real.sin (5363/2048) ≤ (1248574109/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (41/64) 41 64 (4149865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 40 64 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((951717951/1000000000) ≤ Real.cos (639/2048) ∧ Real.cos (639/2048) ≤ (9517179511/10000000000)) ∧ ((3069738451/10000000000) ≤ Real.sin (639/2048) ∧ Real.sin (639/2048) ≤ (767434613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (41/64) 41 64 (1725699/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 40 64 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-967813603/1000000000) ≤ Real.cos (6955/2048) ∧ Real.cos (6955/2048) ≤ (-9678136029/10000000000)) ∧ ((-629170237/2500000000) ≤ Real.sin (6955/2048) ∧ Real.sin (6955/2048) ≤ (-2516680947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (41/64) 41 64 (2991659/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 40 64 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((1866694193/2000000000) ≤ Real.cos (3029/512) ∧ Real.cos (3029/512) ≤ (4666735483/5000000000)) ∧ ((-897438011/2500000000) ≤ Real.sin (3029/512) ∧ Real.sin (3029/512) ≤ (-3589752043/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (41/64) 41 64 (665467/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 40 64 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-479204777/2500000000) ≤ Real.cos (903/512) ∧ Real.cos (903/512) ≤ (-1916819107/10000000000)) ∧ ((981457103/1000000000) ≤ Real.sin (903/512) ∧ Real.sin (903/512) ≤ (9814571031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (41/64) 41 64 (4823127/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 40 64 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-22314261/25000000) ≤ Real.cos (231/64) ∧ Real.cos (231/64) ≤ (-8925704399/10000000000)) ∧ ((-2254539919/5000000000) ≤ Real.sin (231/64) ∧ Real.sin (231/64) ≤ (-4509079837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (41/64) 41 64 (2213847/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 40 64 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((2505700311/5000000000) ≤ Real.cos (5363/1024) ∧ Real.cos (5363/1024) ≤ (5011400623/10000000000)) ∧ ((-8653661873/10000000000) ≤ Real.sin (5363/1024) ∧ Real.sin (5363/1024) ≤ (-540853867/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (41/64) 41 64 (4105897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 40 64 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((9168637161/10000000000) ≤ Real.cos (841/2048) ∧ Real.cos (841/2048) ≤ (4584318581/5000000000)) ∧ ((3992003581/10000000000) ≤ Real.sin (841/2048) ∧ Real.sin (841/2048) ≤ (1996001791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (41/64) 41 64 (959477/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 40 64 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-782919919/5000000000) ≤ Real.cos (3539/2048) ∧ Real.cos (3539/2048) ≤ (-1565839837/10000000000)) ∧ ((395065859/400000000) ≤ Real.sin (3539/2048) ∧ Real.sin (3539/2048) ≤ (2469161619/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (41/64) 41 64 (451323/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 40 64 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-9778369191/10000000000) ≤ Real.cos (3001/1024) ∧ Real.cos (3001/1024) ≤ (-977836919/1000000000)) ∧ ((1046840003/5000000000) ≤ Real.sin (3001/1024) ∧ Real.sin (3001/1024) ≤ (2093680007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (41/64) 41 64 (1707415/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 40 64 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-6254966269/10000000000) ≤ Real.cos (8267/2048) ∧ Real.cos (8267/2048) ≤ (-1563741567/2500000000)) ∧ ((-1950567177/2500000000) ≤ Real.sin (8267/2048) ∧ Real.sin (8267/2048) ≤ (-7802268707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (41/64) 41 64 (811035/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((13:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1688401/8388608) :=
  rpow_hi 13 (by norm_num) (5/8) 40 64 (1688401/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((3416257481/10000000000) ≤ Real.cos (10365/2048) ∧ Real.cos (10365/2048) ≤ (1708128741/5000000000)) ∧ ((-587397547/625000000) ≤ Real.sin (10365/2048) ∧ Real.sin (10365/2048) ≤ (-9398360751/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (41/64) 41 64 (1546861/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((14:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (805991/4194304) :=
  rpow_hi 14 (by norm_num) (5/8) 40 64 (805991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-9861687433/10000000000) ≤ Real.cos (6775/2048) ∧ Real.cos (6775/2048) ≤ (-1232710929/1250000000)) ∧ ((-103590257/625000000) ≤ Real.sin (6775/2048) ∧ Real.sin (6775/2048) ≤ (-1657444111/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-1749051989/2000000000) ≤ Real.cos (5397/2048) ∧ Real.cos (5397/2048) ≤ (-1093157493/1250000000)) ∧ ((4849786439/10000000000) ≤ Real.sin (5397/2048) ∧ Real.sin (5397/2048) ≤ (121244661/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((9450634049/10000000000) ≤ Real.cos (341/1024) ∧ Real.cos (341/1024) ≤ (189012681/200000000)) ∧ ((1634435381/5000000000) ≤ Real.sin (341/1024) ∧ Real.sin (341/1024) ≤ (3268870763/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-4806907781/5000000000) ≤ Real.cos (7005/2048) ∧ Real.cos (7005/2048) ≤ (-9613815561/10000000000)) ∧ ((-1376095051/5000000000) ≤ Real.sin (7005/2048) ∧ Real.sin (7005/2048) ≤ (-2752190101/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((4714063503/5000000000) ≤ Real.cos (3043/512) ∧ Real.cos (3043/512) ≤ (9428127007/10000000000)) ∧ ((-3333229839/10000000000) ≤ Real.sin (3043/512) ∧ Real.sin (3043/512) ≤ (-1666614919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-275436461/1250000000) ≤ Real.cos (459/256) ∧ Real.cos (459/256) ≤ (-2203491687/10000000000)) ∧ ((9754210597/10000000000) ≤ Real.sin (459/256) ∧ Real.sin (459/256) ≤ (4877105299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-548778793/625000000) ≤ Real.cos (233/64) ∧ Real.cos (233/64) ≤ (-8780460687/10000000000)) ∧ ((-149555037/312500000) ≤ Real.sin (233/64) ∧ Real.sin (233/64) ≤ (-4785761183/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((2647957149/5000000000) ≤ Real.cos (5397/1024) ∧ Real.cos (5397/1024) ≤ (5295914299/10000000000)) ∧ ((-4241264309/5000000000) ≤ Real.sin (5397/1024) ∧ Real.sin (5397/1024) ≤ (-8482528617/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((1128095129/1250000000) ≤ Real.cos (57/128) ∧ Real.cos (57/128) ≤ (9024761033/10000000000)) ∧ ((4307399251/10000000000) ≤ Real.sin (57/128) ∧ Real.sin (57/128) ≤ (1076849813/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-1921611151/10000000000) ≤ Real.cos (3613/2048) ∧ Real.cos (3613/2048) ≤ (-38432223/200000000)) ∧ ((9813633913/10000000000) ≤ Real.sin (3613/2048) ∧ Real.sin (3613/2048) ≤ (4906816957/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-197003153/200000000) ≤ Real.cos (6079/2048) ∧ Real.cos (6079/2048) ≤ (-9850157649/10000000000)) ∧ ((172464323/1000000000) ≤ Real.sin (6079/2048) ∧ Real.sin (6079/2048) ≤ (1724643231/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-5945496097/10000000000) ≤ Real.cos (8347/2048) ∧ Real.cos (8347/2048) ≤ (-185796753/312500000)) ∧ ((-8040589293/10000000000) ≤ Real.sin (8347/2048) ∧ Real.sin (8347/2048) ≤ (-2010147323/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((3789720519/10000000000) ≤ Real.cos (10447/2048) ∧ Real.cos (10447/2048) ≤ (94743013/250000000)) ∧ ((-370163247/400000000) ≤ Real.sin (10447/2048) ∧ Real.sin (10447/2048) ≤ (-4627040587/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((9742285037/10000000000) ≤ Real.cos (6201/1024) ∧ Real.cos (6201/1024) ≤ (4871142519/5000000000)) ∧ ((-2255633449/10000000000) ≤ Real.sin (6201/1024) ∧ Real.sin (6201/1024) ≤ (-281954181/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp92 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (41/64) 41 64 (1479981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((15:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (771975/4194304) :=
  rpow_hi 15 (by norm_num) (5/8) 40 64 (771975/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (21/32) 42 64 (10645569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((2:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1345187/2097152) :=
  rpow_hi 2 (by norm_num) (41/64) 41 64 (1345187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (21/32) 42 64 (4079237/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((3:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (8299735/16777216) :=
  rpow_hi 3 (by norm_num) (41/64) 41 64 (8299735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (21/32) 42 64 (1688721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((4:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (6902801/16777216) :=
  rpow_hi 4 (by norm_num) (41/64) 41 64 (6902801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (21/32) 42 64 (729341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((5:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5983323/16777216) :=
  rpow_hi 5 (by norm_num) (41/64) 41 64 (5983323/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (21/32) 42 64 (5176759/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((6:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5323741/16777216) :=
  rpow_hi 6 (by norm_num) (41/64) 41 64 (5323741/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (21/32) 42 64 (146209/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((7:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1205783/4194304) :=
  rpow_hi 7 (by norm_num) (41/64) 41 64 (1205783/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (21/32) 42 64 (4286145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((8:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (4427699/16777216) :=
  rpow_hi 8 (by norm_num) (41/64) 41 64 (4427699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (21/32) 42 64 (3967327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((9:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2052951/8388608) :=
  rpow_hi 9 (by norm_num) (41/64) 41 64 (2052951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (21/32) 42 64 (3702283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((10:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3837913/16777216) :=
  rpow_hi 10 (by norm_num) (41/64) 41 64 (3837913/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (21/32) 42 64 (217363/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((11:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3610589/16777216) :=
  rpow_hi 11 (by norm_num) (41/64) 41 64 (3610589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (21/32) 42 64 (205299/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((12:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3414835/16777216) :=
  rpow_hi 12 (by norm_num) (41/64) 41 64 (3414835/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (21/32) 42 64 (1558347/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((13:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3244145/16777216) :=
  rpow_hi 13 (by norm_num) (41/64) 41 64 (3244145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (21/32) 42 64 (1484373/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((14:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3093727/16777216) :=
  rpow_hi 14 (by norm_num) (41/64) 41 64 (3093727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-9844174017/10000000000) ≤ Real.cos (1699/512) ∧ Real.cos (1699/512) ≤ (-153815219/156250000)) ∧ ((-70339041/400000000) ≤ Real.sin (1699/512) ∧ Real.sin (1699/512) ≤ (-219809503/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((-4412282579/5000000000) ≤ Real.cos (5431/2048) ∧ Real.cos (5431/2048) ≤ (-8824565157/10000000000)) ∧ ((2351969907/5000000000) ≤ Real.sin (5431/2048) ∧ Real.sin (5431/2048) ≤ (940787963/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((9379922561/10000000000) ≤ Real.cos (725/2048) ∧ Real.cos (725/2048) ≤ (4689961281/5000000000)) ∧ ((3466562091/10000000000) ≤ Real.sin (725/2048) ∧ Real.sin (725/2048) ≤ (866640523/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((-9543765097/10000000000) ≤ Real.cos (7055/2048) ∧ Real.cos (7055/2048) ≤ (-1192970637/1250000000)) ∧ ((-373257363/1250000000) ≤ Real.sin (7055/2048) ∧ Real.sin (7055/2048) ≤ (-2986058903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((9514232041/10000000000) ≤ Real.cos (12227/2048) ∧ Real.cos (12227/2048) ≤ (4757116021/5000000000)) ∧ ((-615772317/2000000000) ≤ Real.sin (12227/2048) ∧ Real.sin (12227/2048) ≤ (-192428849/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((-2493002071/10000000000) ≤ Real.cos (3733/2048) ∧ Real.cos (3733/2048) ≤ (-249300207/1000000000)) ∧ ((4842131263/5000000000) ≤ Real.sin (3733/2048) ∧ Real.sin (3733/2048) ≤ (9684262527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-2156043091/2500000000) ≤ Real.cos (7521/2048) ∧ Real.cos (7521/2048) ≤ (-8624172363/10000000000)) ∧ ((-5061980941/10000000000) ≤ Real.sin (7521/2048) ∧ Real.sin (7521/2048) ≤ (-253099047/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((5574590043/10000000000) ≤ Real.cos (5431/1024) ∧ Real.cos (5431/1024) ≤ (1393647511/2500000000)) ∧ ((-8302044679/10000000000) ≤ Real.sin (5431/1024) ∧ Real.sin (5431/1024) ≤ (-4151022339/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((8870039417/10000000000) ≤ Real.cos (983/2048) ∧ Real.cos (983/2048) ≤ (4435019709/5000000000)) ∧ ((4617618513/10000000000) ≤ Real.sin (983/2048) ∧ Real.sin (983/2048) ≤ (2308809257/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((-2274873919/10000000000) ≤ Real.cos (3687/2048) ∧ Real.cos (3687/2048) ≤ (-1137436959/5000000000)) ∧ ((9737810259/10000000000) ≤ Real.sin (3687/2048) ∧ Real.sin (3687/2048) ≤ (486890513/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-9908023727/10000000000) ≤ Real.cos (1539/512) ∧ Real.cos (1539/512) ≤ (-4954011863/5000000000)) ∧ ((676584407/5000000000) ≤ Real.sin (1539/512) ∧ Real.sin (1539/512) ≤ (270633763/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((-5626954971/10000000000) ≤ Real.cos (8427/2048) ∧ Real.cos (8427/2048) ≤ (-562695497/1000000000)) ∧ ((-8266642473/10000000000) ≤ Real.sin (8427/2048) ∧ Real.sin (8427/2048) ≤ (-1033330309/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((4157108967/10000000000) ≤ Real.cos (10529/2048) ∧ Real.cos (10529/2048) ≤ (519638621/1250000000)) ∧ ((-9094968117/10000000000) ≤ Real.sin (10529/2048) ∧ Real.sin (10529/2048) ≤ (-2273742029/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((9826581831/10000000000) ≤ Real.cos (6243/1024) ∧ Real.cos (6243/1024) ≤ (1228322729/1250000000)) ∧ ((-1854262527/10000000000) ≤ Real.sin (6243/1024) ∧ Real.sin (6243/1024) ≤ (-927131263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((3799881973/5000000000) ≤ Real.cos (1449/2048) ∧ Real.cos (1449/2048) ≤ (7599763947/10000000000)) ∧ ((6499506747/10000000000) ≤ Real.sin (1449/2048) ∧ Real.sin (1449/2048) ≤ (1624876687/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp135 : (2840077/16777216) ≤ (((16:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (41/64) 41 64 (2840077/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((16:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 16 (by norm_num) (5/8) 40 64 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt137 : ((23430901/1000000000) ≤ Real.cos (3169/2048) ∧ Real.cos (3169/2048) ≤ (234309011/10000000000)) ∧ ((9997254587/10000000000) ≤ Real.sin (3169/2048) ∧ Real.sin (3169/2048) ≤ (2499313647/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp138 : (1365945/8388608) ≤ (((17:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (41/64) 41 64 (1365945/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((17:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1427775/8388608) :=
  rpow_hi 17 (by norm_num) (5/8) 40 64 (1427775/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt140 : ((-6951001091/10000000000) ≤ Real.cos (4791/2048) ∧ Real.cos (4791/2048) ≤ (-695100109/1000000000)) ∧ ((7189129561/10000000000) ≤ Real.sin (4791/2048) ∧ Real.sin (4791/2048) ≤ (3594564781/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp141 : (2633665/16777216) ≤ (((18:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (41/64) 41 64 (2633665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((18:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2755339/16777216) :=
  rpow_hi 18 (by norm_num) (5/8) 40 64 (2755339/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((-4992791963/5000000000) ≤ Real.cos (1581/512) ∧ Real.cos (1581/512) ≤ (-399423357/400000000)) ∧ ((536762203/10000000000) ≤ Real.sin (1581/512) ∧ Real.sin (1581/512) ≤ (134190551/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp144 : (2544005/16777216) ≤ (((19:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (41/64) 41 64 (2544005/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((19:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1331893/8388608) :=
  rpow_hi 19 (by norm_num) (5/8) 40 64 (1331893/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (43/64) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (14115/1024) ≤ t) (h4 : t ≤ (7073/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14115/1024) ≤ t ∧ t ≤ (7073/512) := ⟨h3, h4⟩
  have hM : (-21/64) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2632725/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (978377245359048261/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2451315004053389441/256000000000000000) := imul_nn (978377245359048261/102400000000000000) (2451315004053389441/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3430113/1048576) (3452191/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6721/2048) (11039/1048576) (by norm_num) hx2
  have hc2r : (-9916662381/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4943351093/5000000000) := cos_encl2 _ (6721/2048) (isub (-9916662381/10000000000) (-4943351093/5000000000) (imul_py (-2475489161/2500000000) (-9901407923/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-14705737/10000000000) (14705737/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1501117107/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-258510361/2000000000) := sin_encl2 _ (6721/2048) (iadd (-1501117107/10000000000) (-258510361/2000000000) (imul_py (-1396873161/10000000000) (-1396795751/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-52121973/5000000000) (52121973/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9916662381/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4943351093/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1501117107/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-258510361/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6224595301/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6138937771/10000000000) := imul_px (-6224595301/10000000000) (-6138937771/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-942237029/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-160516519/2000000000) := imul_px (-942237029/10000000000) (-160516519/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3775404699/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3861062229/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-942237029/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-160516519/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8019627/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1550691245453721747/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7770484717755829927/512000000000000000) := imul_nn (1550691245453721747/102400000000000000) (7770484717755829927/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1351141/524288) (1368603/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (83/32) (8731/524288) (by norm_num) hx3
  have hc3r : (-8623238487/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8448580917/10000000000) := cos_encl2 _ (83/32) (isub (-8623238487/10000000000) (-8448580917/10000000000) (imul_py (-2134125387/2500000000) (-266728683/312500000) pt3.1 hd3.1 (by norm_num)) (imul_px (-86736939/10000000000) (86736939/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2532793567/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1070125423/2000000000) := sin_encl2 _ (83/32) (iadd (2532793567/5000000000) (1070125423/2000000000) (imul_nn (1041549203/2000000000) (2604234117/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-142158881/10000000000) (142158881/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8623238487/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8448580917/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2532793567/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1070125423/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-103049213/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1984873279/5000000000) := imul_px (-103049213/250000000) (-1984873279/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2380174527/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (511527463/2000000000) := imul_nn (2380174527/10000000000) (511527463/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-346563821/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-108684329/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (718968749/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2742273/15625000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6610145/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1956754490719409217/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (490263000810363847/25600000000000000) := imul_nn (1956754490719409217/102400000000000000) (490263000810363847/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271791/1048576) (315985/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (287/1024) (22097/1048576) (by norm_num) hx4
  have hc4r : (9549371829/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (966809111/1000000000) := cos_encl2 _ (287/1024) (isub (9549371829/10000000000) (966809111/1000000000) (imul_nn (384306583/400000000) (2402449591/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-29146373/5000000000) (29146373/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1281529747/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2968694831/10000000000) := sin_encl2 _ (287/1024) (iadd (1281529747/5000000000) (2968694831/10000000000) (imul_nn (345696257/1250000000) (2766184269/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-101255281/5000000000) (101255281/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9549371829/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (966809111/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1281529747/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2968694831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1840892497/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3809182889/10000000000) := imul_nn (1840892497/5000000000) (3809182889/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (988194213/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (146206493/1250000000) := imul_nn (988194213/10000000000) (146206493/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (3335221173/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5782029/15625000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2426131711/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (365588333/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2844917/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (4543443226798830441/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1138355435465268427/51200000000000000) := imul_nn (4543443226798830441/204800000000000000) (1138355435465268427/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (874197/262144) (887083/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (215/64) (6443/262144) (by norm_num) hx5
  have hc5r : (-4908447351/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-606733523/625000000) := cos_encl2 _ (215/64) (isub (-4908447351/5000000000) (-606733523/625000000) (imul_py (-976379007/1000000000) (-9760841/10000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-6638079/1250000000) (6638079/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2400624213/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60000653/312500000) := sin_encl2 _ (215/64) (iadd (-2400624213/10000000000) (-60000653/312500000) (imul_py (-1080324429/5000000000) (-2159996251/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-47995071/2000000000) (47995071/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4908447351/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-606733523/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2400624213/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-60000653/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-832326729/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3210524127/10000000000) := imul_px (-832326729/2500000000) (-3210524127/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-814148979/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-317492831/5000000000) := imul_px (-814148979/10000000000) (-317492831/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (5914257/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (489974433/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (402995683/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1144860501/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1258461/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (5058136981628162583/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2534622945171265597/102400000000000000) := imul_nn (5058136981628162583/204800000000000000) (2534622945171265597/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (766555/131072) (773669/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12033/2048) (3557/131072) (by norm_num) hx6
  have hc6r : (1133672891/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9287963933/10000000000) := cos_encl2 _ (12033/2048) (isub (1133672891/1250000000) (9287963933/10000000000) (imul_nn (2294245823/2500000000) (9180363769/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-26900041/2500000000) (26900041/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-84281923/200000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3714367183/10000000000) := sin_encl2 _ (12033/2048) (iadd (-84281923/200000000) (-3714367183/10000000000) (imul_py (-1982480837/5000000000) (-3963501659/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-62283619/2500000000) (62283619/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1133672891/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9287963933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-84281923/200000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3714367183/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2646053197/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2786765189/10000000000) := imul_nn (2646053197/10000000000) (2786765189/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1264399447/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1083691473/10000000000) := imul_px (-1264399447/10000000000) (-1083691473/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1325983727/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1638369811/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (69516657/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1206029529/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4538579/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (5493304350780511917/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3440855621068632723/128000000000000000) := imul_nn (5493304350780511917/204800000000000000) (3440855621068632723/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (886063/524288) (917201/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1761/1024) (15569/524288) (by norm_num) hx7
  have hc7r : (-11109193/62500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297370199/2500000000) := cos_encl2 _ (1761/1024) (isub (-11109193/62500000) (-297370199/2500000000) (imul_py (-185475369/1250000000) (-370787181/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36708491/1250000000) (36708491/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (246022029/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1986673209/2000000000) := sin_encl2 _ (1761/1024) (iadd (246022029/250000000) (1986673209/2000000000) (imul_nn (9884943447/10000000000) (4944651879/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-44062287/10000000000) (44062287/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-11109193/62500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-297370199/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (246022029/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1986673209/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-96168423/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-15607103/500000000) := imul_px (-96168423/2000000000) (-15607103/500000000) hp7 hc7 (by norm_num)
  have hi7 : (1291215851/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (41987157/156250000) := imul_nn (1291215851/5000000000) (41987157/156250000) hp7 hs7 (by norm_num)
  have hS7 : (2171125339/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1482298781/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2930014987/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3893207577/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (5870263472159537523/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14707890024307782071/512000000000000000) := imul_nn (5870263472159537523/204800000000000000) (14707890024307782071/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3701905/1048576) (3768175/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7295/2048) (33135/1048576) (by norm_num) hx8
  have hc8r : (-4629076511/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-44978243/50000000) := cos_encl2 _ (7295/2048) (isub (-4629076511/5000000000) (-44978243/50000000) (imul_py (-456458991/500000000) (-4562310901/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-64486601/5000000000) (64486601/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-109247817/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-947727691/2500000000) := sin_encl2 _ (7295/2048) (iadd (-109247817/250000000) (-947727691/2500000000) (imul_py (-4081430611/10000000000) (-4079392833/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-288482069/10000000000) (288482069/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4629076511/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-44978243/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-109247817/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-947727691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2289607729/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-430712887/2000000000) := imul_px (-2289607729/10000000000) (-430712887/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-270177697/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-907546633/10000000000) := imul_px (-270177697/2500000000) (-907546633/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-11848239/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (811033127/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1849304199/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (186603809/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1916719/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1550691245454376683/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15540969435505386103/512000000000000000) := imul_nn (1550691245454376683/51200000000000000) (15540969435505386103/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1351141/262144) (1368603/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (83/16) (8731/262144) (by norm_num) hx9
  have hc9r : (1068915639/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2435271869/5000000000) := cos_encl2 _ (83/16) (isub (1068915639/2500000000) (2435271869/5000000000) (imul_nn (4571834561/10000000000) (4574371733/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-59234401/2000000000) (59234401/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-904477401/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8530403/9765625) := sin_encl2 _ (83/16) (iadd (-904477401/1000000000) (-8530403/9765625) (imul_py (-8892419427/10000000000) (-1777497451/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-152354583/10000000000) (152354583/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1068915639/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2435271869/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-904477401/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8530403/9765625) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (47198851/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1112873999/10000000000) := imul_nn (47198851/500000000) (1112873999/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1033323419/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-15066679/78125000) := imul_px (-1033323419/5000000000) (-15066679/78125000) hp9 hs9 (by norm_num)
  have hS9 : (82549463/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (961953563/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-217342639/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (66070377/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3571455/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (650019771751954953/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8143092181376598237/256000000000000000) := imul_nn (650019771751954953/20480000000000000) (8143092181376598237/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (169511/524288) (206297/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (367/1024) (18393/524288) (by norm_num) hx10
  have hc10r : (9235777077/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (948765649/1000000000) := cos_encl2 _ (367/1024) (isub (9235777077/10000000000) (948765649/1000000000) (imul_nn (9358835443/10000000000) (2341149531/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-61529183/5000000000) (61529183/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (198566421/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1918138201/5000000000) := sin_encl2 _ (367/1024) (iadd (198566421/625000000) (1918138201/5000000000) (imul_nn (3505590289/10000000000) (3507748849/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-328527553/10000000000) (328527553/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9235777077/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (948765649/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (198566421/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1918138201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (948294337/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (403937557/2000000000) := imul_nn (948294337/5000000000) (403937557/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (652417349/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (204162129/2500000000) := imul_nn (652417349/10000000000) (204162129/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (340260413/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3943594911/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (43507471/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (468443637/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3349921/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (3384629177553578091/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16960313264509187199/512000000000000000) := imul_nn (3384629177553578091/102400000000000000) (16960313264509187199/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (858253/524288) (896371/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3427/2048) (19059/524288) (by norm_num) hx11
  have hc11r : (-692625507/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-330675323/5000000000) := cos_encl2 _ (3427/2048) (isub (-692625507/5000000000) (-330675323/5000000000) (imul_py (-102363901/1000000000) (-20459253/200000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-90403001/2500000000) (90403001/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9903686013/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9984681677/10000000000) := sin_encl2 _ (3427/2048) (iadd (9903686013/10000000000) (9984681677/10000000000) (imul_nn (3976359/4000000) (994747019/1000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-37211487/10000000000) (37211487/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-692625507/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-330675323/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9903686013/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9984681677/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1106377/40000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-15899519/1250000000) := imul_px (-1106377/40000000) (-15899519/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (1904754707/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (199364989/1000000000) := imul_nn (1904754707/10000000000) (199364989/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (1222744527/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3816398759/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2339829417/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1933712219/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (197481/1048576) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (7014891472348878849/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17575744733956840189/512000000000000000) := imul_nn (7014891472348878849/204800000000000000) (17575744733956840189/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1487059/524288) (1526573/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (2943/1024) (19757/524288) (by norm_num) hx12
  have hc12r : (-9743794741/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9537685981/10000000000) := cos_encl2 _ (2943/1024) (isub (-9743794741/10000000000) (-9537685981/10000000000) (imul_py (-9644164149/10000000000) (-9637316573/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-194591/19531250) (194591/19531250) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (569644093/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (93978283/312500000) := sin_encl2 _ (2943/1024) (iadd (569644093/2500000000) (93978283/312500000) (imul_nn (1321001053/5000000000) (1321939661/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-181712867/5000000000) (181712867/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9743794741/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9537685981/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (569644093/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (93978283/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-917536893/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1727848073/10000000000) := imul_px (-917536893/5000000000) (-1727848073/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (82557421/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (566373453/10000000000) := imul_nn (82557421/2000000000) (566373453/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (152603817/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1044275343/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1376308261/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4433797891/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (748565/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (7240852036111270977/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1814188680533176739/51200000000000000) := imul_nn (7240852036111270977/204800000000000000) (1814188680533176739/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4130947/1048576) (4212605/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2037/512) (40829/1048576) (by norm_num) hx13
  have hc13r : (-6986654361/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-100051367/156250000) := cos_encl2 _ (2037/512) (isub (-6986654361/10000000000) (-100051367/156250000) (imul_py (-3348754753/5000000000) (-6692432343/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-57828971/2000000000) (57828971/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-960830337/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3579721961/5000000000) := sin_encl2 _ (2037/512) (iadd (-960830337/1250000000) (-3579721961/5000000000) (imul_py (-7425857959/10000000000) (-7420228659/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-260784737/10000000000) (260784737/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6986654361/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-100051367/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-960830337/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3579721961/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-623460403/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1097909407/10000000000) := imul_px (-623460403/5000000000) (-1097909407/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1371848987/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-613780097/5000000000) := imul_px (-1371848987/10000000000) (-613780097/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-318252769/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (990641279/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (276153507/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3206237697/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2848823/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (93125735518765317/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2333256561546880387/64000000000000000) := imul_nn (93125735518765317/2560000000000000) (2333256561546880387/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5202311/1048576) (5286521/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10243/2048) (42105/1048576) (by norm_num) hx14
  have hc14r : (492696759/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3235549123/10000000000) := cos_encl2 _ (10243/2048) (isub (492696759/2000000000) (3235549123/10000000000) (imul_nn (2848367369/10000000000) (2850665549/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-192441787/5000000000) (192441787/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9699544181/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-591430183/625000000) := sin_encl2 _ (10243/2048) (iadd (-9699544181/10000000000) (-591430183/625000000) (imul_py (-9585077253/10000000000) (-299292183/312500000) pt36.2 hd14.1 (by norm_num)) (imul_px (-7154183/625000000) (7154183/625000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (492696759/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3235549123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9699544181/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-591430183/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (401408187/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (549406217/10000000000) := imul_nn (401408187/10000000000) (549406217/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-823506253/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-308382681/2000000000) := imul_px (-823506253/5000000000) (-308382681/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-235097351/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (192505937/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-266244971/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (416081073/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-101065617/2000000000) (77141319/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-28734599/78125000) (22991729917/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (2809857309/5000000000) (3845843519/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (1436357861/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (15380279137/5000000000) := iadd (1436357861/10000000000) (15380279137/5000000000) (iadd (-4183356757/10000000000) (5767217809/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-405967667/1250000000) (2659364243/1250000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-546106409/10000000000) (2730051/312500000) hM hI14 (by norm_num)
  have f3 := icmul (-5764543771/2500000000) (-2158678767/1000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (9125842351/5000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (44879195437/10000000000) := isub (9125842351/5000000000) (44879195437/10000000000) (isub (-416887871/1250000000) (21821020353/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (43/64) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (11/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-36054783/2000000000) (-62720029/5000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-22752577061/10000000000) (-21254011437/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-716651593/312500000) (-4275890299/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5533082577/10000000000) (29647447/39062500) hT hr14 (by norm_num)
  have v2 := imul_nx (481847939/10000000000) (540425979/10000000000) hM hi14 (by norm_num)
  have hYI := isub (2496328299/5000000000) (7107898493/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-231/1024) (-215/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-477661752701/2500000000) (-1902135705947/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1895324707/400000000) (51804199219/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-104972134623/10000000000) (-15270656903/2000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-4266108199/5000000000) (-7306066431/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-113504351021/10000000000) (-41829675473/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (118874821/625000000) (88942341/312500000) hwi hr14 (by norm_num)
  have g4 := imul_nx (36661606789/1250000000) (62937190427/2000000000) hw hi14 (by norm_num)
  have hZI := isub (-312783954999/10000000000) (-1452233497/50000000) g3 g4 (by norm_num)
  have hPR2 : (1145046247/1000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (8345802287/2000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (12835926199/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (40654017737/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1145046247/1000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (12835926199/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (43/64) (11/16) (7073/512) (2848823/16777216) (1145046247/1000000000) (12835926199/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (7073/512) ≤ t) (h4 : t ≤ (28323/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7073/512) ≤ t ∧ t ≤ (28323/2048) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (2451315004046953011/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9816003797512250691/1024000000000000000) := imul_nn (2451315004046953011/256000000000000000) (9816003797512250691/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (431485/131072) (432899/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (707/131072) (by norm_num) hx2
  have hc2r : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4935205331/5000000000) := cos_encl2 _ (6753/2048) (isub (-9887290981/10000000000) (-4935205331/5000000000) (imul_py (-9878922679/10000000000) (-2469694741/2500000000) pt39.1 hd2.1 (by norm_num)) (imul_nx (-4184151/5000000000) (4184151/5000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749052561/5000000000) := sin_encl2 _ (6753/2048) (iadd (-320940231/2000000000) (-749052561/5000000000) (imul_py (-193926803/1250000000) (-1551391853/10000000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-53286731/10000000000) (53286731/10000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4935205331/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-749052561/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3205558197/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1266245073/2000000000) := imul_px (-3205558197/5000000000) (-1266245073/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-104052019/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-960936831/10000000000) := imul_px (-104052019/1000000000) (-960936831/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1794441803/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (733754927/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-104052019/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-960936831/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (3885242358871474997/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31115995851972058677/2048000000000000000) := imul_nn (3885242358871474997/256000000000000000) (31115995851972058677/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1368557/524288) (1377299/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (4371/524288) (by norm_num) hx3
  have hc3r : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172432117/200000000) := cos_encl2 _ (5363/2048) (isub (-8705182043/10000000000) (-172432117/200000000) (imul_py (-8663544489/10000000000) (-2165810851/2500000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-20818777/5000000000) (20818777/5000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1266631147/2500000000) := sin_encl2 _ (5363/2048) (iadd (1230473679/2500000000) (1266631147/2500000000) (imul_nn (1248530717/2500000000) (1248574109/2500000000) pt42.2 hd3.1 (by norm_num)) (imul_nx (-9028519/1250000000) (9028519/1250000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-172432117/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1266631147/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4381039587/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4265129609/10000000000) := imul_px (-4381039587/10000000000) (-4265129609/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (486974683/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1274909857/5000000000) := imul_nn (486974683/2000000000) (1274909857/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-792155981/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-298177487/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (55774129/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1588882883/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (4902630008097194967/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963200759501192597/102400000000000000) := imul_nn (4902630008097194967/256000000000000000) (1963200759501192597/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (157989/524288) (169179/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (5595/524288) (by norm_num) hx4
  have hc4r : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (477496929/500000000) := cos_encl2 _ (639/2048) (isub (2370969629/2500000000) (477496929/500000000) (imul_nn (1903327517/2000000000) (9517179511/10000000000) pt45.1 hd4.1 (by norm_num)) (imul_px (-32759069/10000000000) (32759069/10000000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1585651067/5000000000) := sin_encl2 _ (639/2048) (iadd (741999993/2500000000) (1585651067/5000000000) (imul_nn (1534781827/5000000000) (767434613/2500000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-50781841/5000000000) (50781841/5000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (477496929/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1585651067/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3902034681/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2007628021/5000000000) := imul_nn (3902034681/10000000000) (2007628021/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (61057503/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1333368791/10000000000) := imul_nn (61057503/500000000) (1333368791/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (31098787/100000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (854725267/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (523100657/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1461125837/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (11383554354639790191/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558410999389622177/204800000000000000) := imul_nn (11383554354639790191/512000000000000000) (4558410999389622177/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3548043/1048576) (3573877/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (12917/1048576) (by norm_num) hx5
  have hc5r : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1929279939/2000000000) := cos_encl2 _ (6955/2048) (isub (-2427284511/2500000000) (-1929279939/2000000000) (imul_py (-967813603/1000000000) (-9677401709/10000000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-15501007/5000000000) (15501007/5000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2397268801/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2635902143/10000000000) (-2397268801/10000000000) (imul_py (-629170237/2500000000) (-629122499/2500000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-23844239/2000000000) (23844239/2000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1929279939/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2397268801/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-177539347/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3440229709/10000000000) := imul_px (-177539347/500000000) (-3440229709/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-963991537/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-213736617/2500000000) := imul_px (-963991537/10000000000) (-213736617/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-5511353/125000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-21328641/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (412877937/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1033652603/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (12673114725843426833/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10149600689394281847/409600000000000000) := imul_nn (12673114725843426833/512000000000000000) (10149600689394281847/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3094497/524288) (3108895/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (7199/524288) (by norm_num) hx6
  have hc6r : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4691380931/5000000000) := cos_encl2 _ (3029/512) (isub (46416501/50000000) (4691380931/5000000000) (imul_nn (1166573887/1250000000) (4666735483/5000000000) pt51.1 hd6.1 (by norm_num)) (imul_nx (-3080681/625000000) (3080681/625000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3461255719/10000000000) := sin_encl2 _ (3029/512) (iadd (-3717909961/10000000000) (-3461255719/10000000000) (imul_py (-897438011/2500000000) (-897353409/2500000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-128157917/10000000000) (128157917/10000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4691380931/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3461255719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (589154237/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3061867229/10000000000) := imul_nn (589154237/2000000000) (3061867229/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-606630907/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-274580891/2500000000) := imul_px (-606630907/5000000000) (-274580891/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (500972589/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (760134647/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (219124967/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (484490821/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (13763422484261622667/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13778503287929716473/512000000000000000) := imul_nn (13763422484261622667/512000000000000000) (13778503287929716473/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1833897/1048576) (1864791/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (15447/1048576) (by norm_num) hx7
  have hc7r : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-70881147/400000000) := cos_encl2 _ (903/512) (isub (-2061401551/10000000000) (-70881147/400000000) (imul_py (-479204777/2500000000) (-958305559/5000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-144582443/10000000000) (144582443/10000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4921404237/5000000000) := sin_encl2 _ (903/512) (iadd (1957053727/2000000000) (4921404237/5000000000) (imul_nn (4906753039/5000000000) (9814571031/10000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-28237443/10000000000) (28237443/10000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-70881147/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4921404237/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-61090901/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-50942417/1000000000) := imul_px (-61090901/1000000000) (-50942417/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (87908643/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1458488371/5000000000) := imul_nn (87908643/312500000) (1458488371/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (378790787/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1265557209/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (325132651/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (242872399/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp58 rp59 h1 h2
  have hx8r : (14707890024294866773/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58896022785023230821/2048000000000000000) := imul_nn (14707890024294866773/512000000000000000) (58896022785023230821/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1884083/524288) (1900621/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (8269/524288) (by norm_num) hx8
  have hc8r : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8853477653/10000000000) := cos_encl2 _ (231/64) (isub (-8996821003/10000000000) (-8853477653/10000000000) (imul_py (-22314261/25000000) (-557787141/625000000) pt57.1 hd8.1 (by norm_num)) (imul_nx (-71116603/10000000000) (71116603/10000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4367744003/10000000000) := sin_encl2 _ (231/64) (iadd (-4649854851/10000000000) (-4367744003/10000000000) (imul_py (-2254539919/5000000000) (-563564877/1250000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-140775013/10000000000) (140775013/10000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8853477653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4367744003/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2452776821/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1168265637/5000000000) := imul_px (-2452776821/10000000000) (-1168265637/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-633838119/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-576348123/5000000000) := imul_px (-633838119/5000000000) (-576348123/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-279411443/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (24322893/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (61989071/312500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1366631069/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp61 rp62 h1 h2
  have hx9r : (3885242358873115933/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62231991703918994853/2048000000000000000) := imul_nn (3885242358873115933/128000000000000000) (62231991703918994853/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1368557/262144) (1377299/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (4371/262144) (by norm_num) hx9
  have hc9r : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5155692143/10000000000) := cos_encl2 _ (5363/1024) (isub (2433206229/5000000000) (5155692143/10000000000) (imul_nn (2505351989/5000000000) (5011400623/10000000000) pt60.1 hd9.1 (by norm_num)) (imul_nx (-450911/31250000) (450911/31250000) pt60.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4284449303/5000000000) := sin_encl2 _ (5363/1024) (iadd (-8737222177/10000000000) (-4284449303/5000000000) (imul_py (-8653661873/10000000000) (-865245891/1000000000) pt60.2 hd9.1 (by norm_num)) (imul_px (-5222519/625000000) (5222519/625000000) pt60.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5155692143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4284449303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (119095971/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1305827171/10000000000) := imul_nn (119095971/1000000000) (1305827171/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2212952557/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-419414223/2000000000) := imul_px (-2212952557/10000000000) (-419414223/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (79017103/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (300082063/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-45860457/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (636191023/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (1628618436274026703/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32608058794447814487/1024000000000000000) := imul_nn (1628618436274026703/51200000000000000) (32608058794447814487/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (412115/1048576) (449069/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (18477/1048576) (by norm_num) hx10
  have hc10r : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9238980419/10000000000) := cos_encl2 _ (841/2048) (isub (2274217617/2500000000) (9238980419/10000000000) (imul_nn (366688549/400000000) (4584318581/5000000000) pt63.1 hd10.1 (by norm_num)) (imul_px (-70343257/10000000000) (70343257/10000000000) pt63.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1038391127/2500000000) := sin_encl2 _ (841/2048) (iadd (1914911447/5000000000) (1038391127/2500000000) (imul_nn (199569191/500000000) (1996001791/5000000000) pt63.2 hd10.1 (by norm_num)) (imul_px (-80780463/5000000000) (80780463/5000000000) pt63.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9238980419/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1038391127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1040487049/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2190908687/10000000000) := imul_nn (1040487049/5000000000) (2190908687/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (876099343/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (984965889/10000000000) := imul_nn (876099343/10000000000) (984965889/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1356555461/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1845659501/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (323398529/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (101322307/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp67 rp68 h1 h2
  have hx11r : (8480156632248125341/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67915587811493525949/2048000000000000000) := imul_nn (8480156632248125341/256000000000000000) (67915587811493525949/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1792731/1048576) (1831205/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (19237/1048576) (by norm_num) hx11
  have hc11r : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1384381023/10000000000) := cos_encl2 _ (3539/2048) (isub (-218379393/1250000000) (-1384381023/10000000000) (imul_py (-782919919/5000000000) (-1565576329/10000000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-90597653/5000000000) (90597653/5000000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1238171639/1250000000) := sin_encl2 _ (3539/2048) (iadd (9846257749/10000000000) (1238171639/1250000000) (imul_nn (1974996877/2000000000) (2469161619/2500000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-7181659/2500000000) (7181659/2500000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1384381023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1238171639/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-390329611/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-59585857/2000000000) := imul_px (-390329611/10000000000) (-59585857/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (211898927/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (442619651/2000000000) := imul_nn (211898927/1000000000) (442619651/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (2322781311/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3393389717/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (345723291/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3834255167/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp70 rp71 h1 h2
  have hx12r : (17575744733943896599/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70380011041970816439/2048000000000000000) := imul_nn (17575744733943896599/512000000000000000) (70380011041970816439/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1526567/524288) (1546457/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (9945/524288) (by norm_num) hx12
  have hc12r : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2434223971/2500000000) := cos_encl2 _ (3001/1024) (isub (-9818083333/10000000000) (-2434223971/2500000000) (imul_py (-9778369191/10000000000) (-4888305013/5000000000) pt69.1 hd12.1 (by norm_num)) (imul_px (-19857071/5000000000) (19857071/5000000000) pt69.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2279161807/10000000000) := sin_encl2 _ (3001/1024) (iadd (381564309/2000000000) (2279161807/10000000000) (imul_nn (418660669/2000000000) (2093680007/10000000000) pt69.2 hd12.1 (by norm_num)) (imul_nx (-927409/50000000) (927409/50000000) pt69.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2434223971/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2279161807/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2077488933/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-39636903/200000000) := imul_px (-2077488933/10000000000) (-39636903/200000000) hp12 hc12 (by norm_num)
  have hi12 : (9707937/250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (30141661/625000000) := imul_nn (9707937/250000000) (30141661/625000000) hp12 hs12 (by norm_num)
  have hS12 : (122646189/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1411544567/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (6160359/19531250) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4316521743/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13r : (18141886805318816727/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264706065140840489/204800000000000000) := imul_nn (18141886805318816727/512000000000000000) (7264706065140840489/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1053023/262144) (1063329/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (5153/262144) (by norm_num) hx13
  have hc13r : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6100387549/10000000000) := cos_encl2 _ (8267/2048) (isub (-6408336519/10000000000) (-6100387549/10000000000) (imul_py (-6254966269/10000000000) (-6253757799/10000000000) pt72.1 hd13.1 (by norm_num)) (imul_nx (-613481/40000000) (613481/40000000) pt72.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383890329/500000000) := sin_encl2 _ (8267/2048) (iadd (-317008937/400000000) (-383890329/500000000) (imul_py (-1950567177/2500000000) (-7800761297/10000000000) pt72.2 hd13.1 (by norm_num)) (imul_nx (-122954717/10000000000) (122954717/10000000000) pt72.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6100387549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-383890329/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1289825653/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1179606393/10000000000) := imul_px (-1289825653/10000000000) (-1179606393/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-797567079/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-742312653/5000000000) := imul_px (-797567079/5000000000) (-742312653/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-41781331/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (115969087/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (31179393/200000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2831896437/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp76 rp77 h1 h2
  have hx14r : (233325656154526067/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9343252593339784137/256000000000000000) := imul_nn (233325656154526067/6400000000000000) (9343252593339784137/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5285777/1048576) (5327983/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (21103/1048576) (by norm_num) hx14
  have hc14r : (3226419967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (72108063/200000000) := cos_encl2 _ (10365/2048) (isub (3226419967/10000000000) (72108063/200000000) (imul_nn (683113127/2000000000) (1708128741/5000000000) pt75.1 hd14.1 (by norm_num)) (imul_nx (-47286417/2500000000) (47286417/2500000000) pt75.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1183389283/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9327703923/10000000000) := sin_encl2 _ (10365/2048) (iadd (-1183389283/1250000000) (-9327703923/10000000000) (imul_py (-587397547/625000000) (-1879291487/2000000000) pt75.2 hd14.1 (by norm_num)) (imul_px (-8594189/1250000000) (8594189/1250000000) pt75.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3226419967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (72108063/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1183389283/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9327703923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (594952489/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (86603239/1250000000) := imul_nn (594952489/10000000000) (86603239/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1819231247/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-430007619/2500000000) := imul_px (-1819231247/10000000000) (-430007619/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-224790393/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (462382043/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-260261597/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1111865961/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-346786533/10000000000) (33718559/2000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-3599311139/10000000000) (7688325101/5000000000) hT hI14 (by norm_num)
  have e3 := icmul (4164667423/5000000000) (606222673/625000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (2191618587/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (5048961153/2000000000) := iadd (2191618587/5000000000) (5048961153/2000000000) (iadd (-493262209/1250000000) (15545242997/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-6217517873/10000000000) (3197277003/2500000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-52118717/1250000000) (97598099/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-12734618729/5000000000) (-3010053333/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (4441327673/2500000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (19337647603/5000000000) := isub (4441327673/2500000000) (19337647603/5000000000) (isub (-1578778993/2500000000) (3301514437/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-259809717/10000000000) (-4276221/200000000) hM hr14 (by norm_num)
  have u2 := imul_px (-25159221977/10000000000) (-185635003/78125000) hT hi14 (by norm_num)
  have hY := iadd (-12709515847/5000000000) (-11987545717/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (821894327/1000000000) (9581498197/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (38633497/625000000) (341105859/5000000000) hM hi14 (by norm_num)
  have hYI := isub (235522861/312500000) (1792672449/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-123/512) (-115/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-957488948107/5000000000) (-955318622589/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8634033203/2500000000) (9723930359/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-132674630741/10000000000) (-113673838459/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-3538015591/5000000000) (-1188064019/2000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-139750661923/10000000000) (-59807079277/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2054735817/10000000000) (168424773/625000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (82158857257/2500000000) (348378762611/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-173162013397/5000000000) (-16297031633/500000000) g3 g4 (by norm_num)
  have hPR2 : (971183357/625000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (37242332573/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2805544257/2500000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (32966806617/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (971183357/625000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2805544257/2500000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (5/8) (41/64) (28323/2048) (805991/4194304) (971183357/625000000) (2805544257/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (28323/2048) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28323/2048) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (9816003797486476761/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (9816003797486476761/1024000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3463189/1048576) (3474411/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6775/2048) (5611/1048576) (by norm_num) hx2
  have hc2r : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463169287/2500000000) := cos_encl2 _ (6775/2048) (isub (-9870556527/10000000000) (-2463169287/2500000000) (imul_py (-9861687433/10000000000) (-4930773121/5000000000) pt78.1 hd2.1 (by norm_num)) (imul_nx (-4434547/5000000000) (4434547/5000000000) pt78.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-802324917/5000000000) := sin_encl2 _ (6775/2048) (iadd (-1710214659/10000000000) (-802324917/5000000000) (imul_py (-103590257/625000000) (-1657420381/10000000000) pt78.2 hd2.1 (by norm_num)) (imul_nx (-52770547/10000000000) (52770547/10000000000) pt78.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2463169287/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-802324917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6400265441/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6319850471/10000000000) := imul_px (-6400265441/10000000000) (-6319850471/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1108937247/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-514639161/5000000000) := imul_px (-1108937247/10000000000) (-514639161/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3599734559/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3680149529/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1108937247/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-514639161/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (15557997925960241247/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (15557997925960241247/1024000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688623/262144) (693009/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5397/2048) (2193/262144) (by norm_num) hx3
  have hc3r : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1740876481/2000000000) := cos_encl2 _ (5397/2048) (isub (-878583147/1000000000) (-1740876481/2000000000) (imul_py (-1749051989/2000000000) (-874495393/1000000000) pt79.1 hd3.1 (by norm_num)) (imul_px (-1622861/400000000) (1622861/400000000) pt79.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4922946059/10000000000) := sin_encl2 _ (5397/2048) (iadd (1194114279/2500000000) (4922946059/10000000000) (imul_nn (969923347/2000000000) (121244661/250000000) pt79.2 hd3.1 (by norm_num)) (imul_nx (-73159619/10000000000) (73159619/10000000000) pt79.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1740876481/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4922946059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4421627863/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2153039687/5000000000) := imul_px (-4421627863/10000000000) (-2153039687/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2362925077/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (495512247/2000000000) := imul_nn (2362925077/10000000000) (495512247/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-102736663/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-125185969/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (125398783/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1448282913/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (19632007594986123717/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (19632007594986123717/1024000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (337981/1048576) (360387/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (341/1024) (11203/1048576) (by norm_num) hx4
  have hc4r : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9485558709/10000000000) := cos_encl2 _ (341/1024) (isub (9415170003/10000000000) (9485558709/10000000000) (imul_nn (4725047331/5000000000) (189012681/200000000) pt80.1 hd4.1 (by norm_num)) (imul_px (-34924659/10000000000) (34924659/10000000000) pt80.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (421230183/1250000000) := sin_encl2 _ (341/1024) (iadd (3167713493/10000000000) (421230183/1250000000) (imul_nn (1634342097/5000000000) (3268870763/10000000000) pt80.2 hd4.1 (by norm_num)) (imul_px (-100970701/10000000000) (100970701/10000000000) pt80.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9485558709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (421230183/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3873765339/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (398818763/1000000000) := imul_nn (3873765339/10000000000) (398818763/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (325829983/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1416844327/10000000000) := imul_nn (325829983/2500000000) (1416844327/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (610374407/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (672451557/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1278653881/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (71628181/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (45584109993844588941/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (45584109993844588941/2048000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786849/524288) (1799711/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7005/2048) (6431/524288) (by norm_num) hx5
  have hc5r : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4789666759/5000000000) := cos_encl2 _ (7005/2048) (isub (-2411893591/2500000000) (-4789666759/5000000000) (imul_py (-4806907781/5000000000) (-60081827/62500000) pt81.1 hd5.1 (by norm_num)) (imul_nx (-16879401/5000000000) (16879401/5000000000) pt81.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-82314327/312500000) := sin_encl2 _ (7005/2048) (iadd (-2870114693/10000000000) (-82314327/312500000) (imul_py (-1376095051/5000000000) (-550396611/2000000000) pt81.2 hd5.1 (by norm_num)) (imul_nx (-117924591/10000000000) (117924591/10000000000) pt81.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4789666759/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-82314327/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3528272119/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3416311661/10000000000) := imul_px (-3528272119/10000000000) (-3416311661/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-104964681/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-187878721/2000000000) := imul_px (-104964681/1000000000) (-187878721/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-119100021/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-13513469/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (188457619/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (385146727/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (50748003446919748083/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (50748003446919748083/2048000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6217783/1048576) (6246345/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3043/512) (14281/1048576) (by norm_num) hx6
  have hc6r : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4736761837/5000000000) := cos_encl2 _ (3043/512) (isub (9381855933/10000000000) (4736761837/5000000000) (imul_nn (47136263/50000000) (9428127007/10000000000) pt82.1 hd6.1 (by norm_num)) (imul_nx (-45396667/10000000000) (45396667/10000000000) pt82.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-64090301/200000000) := sin_encl2 _ (3043/512) (iadd (-108176109/312500000) (-64090301/200000000) (imul_py (-3333229839/10000000000) (-3332920699/10000000000) pt82.2 hd6.1 (by norm_num)) (imul_px (-128405649/10000000000) (128405649/10000000000) pt82.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4736761837/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-64090301/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2977044831/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2415223/7812500) := imul_nn (2977044831/10000000000) (2415223/7812500) hp6 hc6 (by norm_num)
  have hi6 : (-1129632023/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1016854771/10000000000) := imul_px (-1129632023/10000000000) (-1016854771/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2500644747/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (759357891/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (378028929/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (56804929/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (55114013151667176417/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (55114013151667176417/2048000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1864451/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (459/256) (15613/1048576) (by norm_num) hx7
  have hc7r : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-514502497/2500000000) := cos_encl2 _ (459/256) (isub (-18789833/80000000) (-514502497/2500000000) (imul_py (-275436461/1250000000) (-88129897/400000000) pt83.1 hd7.1 (by norm_num)) (imul_px (-145237437/10000000000) (145237437/10000000000) pt83.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4893509983/5000000000) := sin_encl2 _ (459/256) (iadd (2430079989/2500000000) (4893509983/5000000000) (imul_nn (2438282331/2500000000) (4877105299/5000000000) pt83.2 hd7.1 (by norm_num)) (imul_nx (-4101171/1250000000) (4101171/1250000000) pt83.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-514502497/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4893509983/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-348030151/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-591638299/10000000000) := imul_px (-348030151/5000000000) (-591638299/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (69860127/250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (116017739/400000000) := imul_nn (69860127/250000000) (116017739/400000000) hp7 hs7 (by norm_num)
  have hS7 : (360916889/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (489158653/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3172434009/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3809322339/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp58 rp59 h1 h2
  have hx8r : (58896022784971513023/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (58896022784971513023/2048000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3800759/1048576) (3834185/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (233/64) (16713/1048576) (by norm_num) hx8
  have hc8r : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8703066281/10000000000) := cos_encl2 _ (233/64) (isub (-4428369891/5000000000) (-8703066281/10000000000) (imul_py (-548778793/625000000) (-70234763/80000000) pt84.1 hd8.1 (by norm_num)) (imul_nx (-38139547/5000000000) (38139547/5000000000) pt84.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4645203639/10000000000) := sin_encl2 _ (233/64) (iadd (-492571083/1000000000) (-4645203639/10000000000) (imul_py (-149555037/312500000) (-957030657/2000000000) pt84.2 hd8.1 (by norm_num)) (imul_nx (-69974823/5000000000) (69974823/5000000000) pt84.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8703066281/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4645203639/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-241458689/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2296836039/10000000000) := imul_px (-241458689/1000000000) (-2296836039/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1342882041/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-306480233/2500000000) := imul_px (-1342882041/10000000000) (-306480233/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-122000489/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (74478613/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (57173499/312500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2583401407/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp61 rp62 h1 h2
  have hx9r : (15557997925966812183/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (15557997925966812183/512000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5508985/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5397/1024) (17543/1048576) (by norm_num) hx9
  have hc9r : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (271891481/500000000) := cos_encl2 _ (5397/1024) (isub (1030651561/2000000000) (271891481/500000000) (imul_nn (2647586563/5000000000) (5295914299/10000000000) pt85.1 hd9.1 (by norm_num)) (imul_nx (-141915321/10000000000) (141915321/10000000000) pt85.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1049092399/1250000000) := sin_encl2 _ (5397/1024) (iadd (-8571130899/10000000000) (-1049092399/1250000000) (imul_py (-4241264309/5000000000) (-8481341473/10000000000) pt85.2 hd9.1 (by norm_num)) (imul_px (-88602281/10000000000) (88602281/10000000000) pt85.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (271891481/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1049092399/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (50446381/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1377286593/10000000000) := imul_nn (50446381/400000000) (1377286593/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2170885169/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-256744941/1250000000) := imul_px (-2170885169/10000000000) (-256744941/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (16278927/250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1526243819/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-341333201/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (529441879/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (6521611758884385453/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (6521611758884385453/204800000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (448661/1048576) (485227/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (57/128) (18283/1048576) (by norm_num) hx10
  have hc10r : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1819972993/2000000000) := cos_encl2 _ (57/128) (isub (2237071317/2500000000) (1819972993/2000000000) (imul_nn (22558473/25000000) (9024761033/10000000000) pt86.1 hd10.1 (by norm_num)) (imul_px (-18775983/2500000000) (18775983/2500000000) pt86.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2232377617/5000000000) := sin_encl2 _ (57/128) (iadd (4149388511/10000000000) (2232377617/5000000000) (imul_nn (4306744493/10000000000) (1076849813/2500000000) pt86.2 hd10.1 (by norm_num)) (imul_px (-78677991/5000000000) (78677991/5000000000) pt86.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1819972993/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2232377617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (511746043/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2157919197/10000000000) := imul_nn (511746043/2500000000) (2157919197/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (949202261/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1058760879/10000000000) := imul_nn (949202261/10000000000) (1058760879/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (674535313/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (460520377/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30393453/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (794101379/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp67 rp68 h1 h2
  have hx11r : (33957793905720861591/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33994961282475151551/1024000000000000000) := imul_nn (33957793905720861591/1024000000000000000) (33994961282475151551/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (915395/524288) (934461/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3613/2048) (9533/524288) (by norm_num) hx11
  have hc11r : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-871427299/5000000000) := cos_encl2 _ (3613/2048) (isub (-16406641/78125000) (-871427299/5000000000) (imul_py (-1921611151/10000000000) (-384258699/2000000000) pt87.1 hd11.1 (by norm_num)) (imul_px (-178438897/10000000000) (178438897/10000000000) pt87.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4924287049/5000000000) := sin_encl2 _ (3613/2048) (iadd (9777071473/10000000000) (4924287049/5000000000) (imul_nn (9812011657/10000000000) (4906816957/5000000000) pt87.2 hd11.1 (by norm_num)) (imul_nx (-4367523/1250000000) (4367523/1250000000) pt87.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-871427299/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4924287049/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-469201619/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-187537757/5000000000) := imul_px (-469201619/10000000000) (-187537757/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2104099859/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2200407991/10000000000) := imul_nn (2104099859/10000000000) (2200407991/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2228939633/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1654543751/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2711968919/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3788610749/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp70 rp71 h1 h2
  have hx12r : (70380011041918985349/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35228521574057136061/1024000000000000000) := imul_nn (70380011041918985349/2048000000000000000) (35228521574057136061/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3092575/1048576) (3132321/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6079/2048) (19873/1048576) (by norm_num) hx12
  have hc12r : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9815702521/10000000000) := cos_encl2 _ (6079/2048) (isub (-9882843727/10000000000) (-9815702521/10000000000) (imul_py (-197003153/200000000) (-4924194299/5000000000) pt88.1 hd12.1 (by norm_num)) (imul_px (-32686077/10000000000) (32686077/10000000000) pt88.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1911327061/10000000000) := sin_encl2 _ (6079/2048) (iadd (76882483/500000000) (1911327061/10000000000) (imul_nn (172433349/1000000000) (1724643231/10000000000) pt88.2 hd12.1 (by norm_num)) (imul_nx (-18668383/1000000000) (18668383/1000000000) pt88.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9815702521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1911327061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2091192117/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-249735679/1250000000) := imul_px (-2091192117/10000000000) (-249735679/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (62594559/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (2022167/50000000) := imul_nn (62594559/2000000000) (2022167/50000000) hp12 hs12 (by norm_num)
  have hS12 : (34436879/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (131120207/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1512470857/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4193044149/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13r : (72647060651356545477/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3636328704074487011/102400000000000000) := imul_nn (72647060651356545477/2048000000000000000) (3636328704074487011/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4253301/1048576) (4294027/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8347/2048) (20363/1048576) (by norm_num) hx13
  have hc13r : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-578822941/1000000000) := cos_encl2 _ (8347/2048) (isub (-6101641689/10000000000) (-578822941/1000000000) (imul_py (-5945496097/10000000000) (-2972187501/5000000000) pt89.1 hd13.1 (by norm_num)) (imul_nx (-19518199/1250000000) (19518199/1250000000) pt89.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7923613571/10000000000) := sin_encl2 _ (8347/2048) (iadd (-4078024433/5000000000) (-7923613571/10000000000) (imul_py (-8040589293/10000000000) (-1004884143/1250000000) pt89.2 hd13.1 (by norm_num)) (imul_nx (-115459573/10000000000) (115459573/10000000000) pt89.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-578822941/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7923613571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1228096239/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1119245681/10000000000) := imul_px (-1228096239/10000000000) (-1119245681/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-820796553/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-766077987/5000000000) := imul_px (-820796553/5000000000) (-766077987/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1090348723/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (191956389/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (10807411/78125000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (106435527/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp76 rp77 h1 h2
  have hx14r : (934325259333329817/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4676739470246023363/128000000000000000) := imul_nn (934325259333329817/25600000000000000) (4676739470246023363/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5327857/1048576) (5369871/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10447/2048) (21007/1048576) (by norm_num) hx14
  have hc14r : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (993778817/2500000000) := cos_encl2 _ (10447/2048) (isub (180178263/500000000) (993778817/2500000000) (imul_nn (473620001/1250000000) (94743013/250000000) pt90.1 hd14.1 (by norm_num)) (imul_nx (-46348687/2500000000) (46348687/2500000000) pt90.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1147037681/1250000000) := sin_encl2 _ (10447/2048) (iadd (-1166250477/1250000000) (-1147037681/1250000000) (imul_py (-370163247/400000000) (-9252224089/10000000000) pt90.2 hd14.1 (by norm_num)) (imul_px (-75922641/10000000000) (75922641/10000000000) pt90.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (993778817/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1147037681/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (664498157/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (381935493/5000000000) := imul_nn (664498157/10000000000) (381935493/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-89644183/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-169211183/1000000000) := imul_px (-89644183/500000000) (-169211183/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-212925283/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (7646619/80000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-102383763/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (193755269/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp92 rp93 h1 h2
  have hx15r : (76700105845791298533/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149968858207182443/4000000000000000) := imul_nn (76700105845791298533/2048000000000000000) (149968858207182443/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6328191/1048576) (6371457/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6201/1024) (21633/1048576) (by norm_num) hx15
  have hc15r : (242341903/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9788820643/10000000000) := cos_encl2 _ (6201/1024) (isub (242341903/250000000) (9788820643/10000000000) (imul_nn (389608469/400000000) (4871142519/5000000000) pt91.1 hd15.1 (by norm_num)) (imul_nx (-9307121/2000000000) (9307121/2000000000) pt91.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2456624939/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2054161923/10000000000) := sin_encl2 _ (6201/1024) (iadd (-2456624939/10000000000) (-2054161923/10000000000) (imul_py (-2255633449/10000000000) (-2255153413/10000000000) pt91.2 hd15.1 (by norm_num)) (imul_px (-20099149/1000000000) (20099149/1000000000) pt91.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (242341903/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9788820643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2456624939/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2054161923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (427557721/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (900831797/5000000000) := imul_nn (427557721/2500000000) (900831797/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-452149639/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-181205309/5000000000) := imul_px (-452149639/10000000000) (-181205309/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (642190159/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2757490969/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-861684691/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (606365727/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-517029557/5000000000) (-14424193/312500000) hM hS15 (by norm_num)
  have e2 := imul_px (-1192978893/1000000000) (1049370961/1250000000) hT hI15 (by norm_num)
  have e3 := icmul (1282673163/500000000) (2702495391/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (793100951/625000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (17479173711/5000000000) := iadd (793100951/625000000) (17479173711/5000000000) (iadd (-3240962011/2500000000) (991674189/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17762453001/10000000000) (7635341693/2000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-56846787/2500000000) (4039147/125000000) hM hI15 (by norm_num)
  have f3 := icmul (-1356448917/2000000000) (-543615927/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (22875480511/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (22593170099/5000000000) := isub (22875480511/10000000000) (22593170099/5000000000) (isub (17439321241/10000000000) (38404095613/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-84452981/1250000000) (-614614223/10000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-3129944059/5000000000) (-5011990201/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-3467755983/5000000000) (-703325553/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (23651791663/10000000000) (24943539817/10000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (26048263/2000000000) (33911223/2000000000) hM hi15 (by norm_num)
  have hYI := isub (5870558887/2500000000) (12406649251/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-123/512) (-115/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-959583439827/5000000000) (-1914821646213/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (34573974609/10000000000) (19469146729/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-345769309789/10000000000) (-32747871167/1000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-880296767/5000000000) (-25059951/200000000) hwi hi15 (by norm_num)
  have hZ := iadd (-347529903323/10000000000) (-16436585461/500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1182589583/2000000000) (3507685287/5000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (4337198101/625000000) (43387530591/5000000000) hw hi15 (by norm_num)
  have hZI := isub (-80862113267/10000000000) (-31189899521/5000000000) g3 g4 (by norm_num)
  have hPR2 : (6786097871/5000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (9149954033/2500000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10019597297/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (6619733597/2000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6786097871/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10019597297/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (5/8) (41/64) (14177/1024) (771975/4194304) (6786097871/5000000000) (10019597297/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (7073/512) ≤ t) (h4 : t ≤ (28323/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7073/512) ≤ t ∧ t ≤ (28323/2048) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (2451315004046953011/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9816003797512250691/1024000000000000000) := imul_nn (2451315004046953011/256000000000000000) (9816003797512250691/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (431485/131072) (432899/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (707/131072) (by norm_num) hx2
  have hc2r : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4935205331/5000000000) := cos_encl2 _ (6753/2048) (isub (-9887290981/10000000000) (-4935205331/5000000000) (imul_py (-9878922679/10000000000) (-2469694741/2500000000) pt39.1 hd2.1 (by norm_num)) (imul_nx (-4184151/5000000000) (4184151/5000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749052561/5000000000) := sin_encl2 _ (6753/2048) (iadd (-320940231/2000000000) (-749052561/5000000000) (imul_py (-193926803/1250000000) (-1551391853/10000000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-53286731/10000000000) (53286731/10000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4935205331/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-749052561/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3171027969/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1252605173/2000000000) := imul_px (-3171027969/5000000000) (-1252605173/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1029311721/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-950585689/10000000000) := imul_px (-1029311721/10000000000) (-950585689/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1828972031/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (747394827/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1029311721/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-950585689/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp96 rp97 h1 h2
  have hx3r : (3885242358871474997/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31115995851972058677/2048000000000000000) := imul_nn (3885242358871474997/256000000000000000) (31115995851972058677/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1368557/524288) (1377299/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (4371/524288) (by norm_num) hx3
  have hc3r : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172432117/200000000) := cos_encl2 _ (5363/2048) (isub (-8705182043/10000000000) (-172432117/200000000) (imul_py (-8663544489/10000000000) (-2165810851/2500000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-20818777/5000000000) (20818777/5000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1266631147/2500000000) := sin_encl2 _ (5363/2048) (iadd (1230473679/2500000000) (1266631147/2500000000) (imul_nn (1248530717/2500000000) (1248574109/2500000000) pt42.2 hd3.1 (by norm_num)) (imul_nx (-9028519/1250000000) (9028519/1250000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-172432117/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1266631147/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-269154847/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-104813497/250000000) := imul_px (-269154847/625000000) (-104813497/250000000) hp3 hc3 (by norm_num)
  have hi3 : (478686691/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3916287/15625000) := imul_nn (478686691/2000000000) (3916287/15625000) hp3 hs3 (by norm_num)
  have hS3 : (-64853349/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-91113149/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (682060867/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1555837991/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp98 rp99 h1 h2
  have hx4r : (4902630008097194967/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963200759501192597/102400000000000000) := imul_nn (4902630008097194967/256000000000000000) (1963200759501192597/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (157989/524288) (169179/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (5595/524288) (by norm_num) hx4
  have hc4r : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (477496929/500000000) := cos_encl2 _ (639/2048) (isub (2370969629/2500000000) (477496929/500000000) (imul_nn (1903327517/2000000000) (9517179511/10000000000) pt45.1 hd4.1 (by norm_num)) (imul_px (-32759069/10000000000) (32759069/10000000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1585651067/5000000000) := sin_encl2 _ (639/2048) (iadd (741999993/2500000000) (1585651067/5000000000) (imul_nn (1534781827/5000000000) (767434613/2500000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-50781841/5000000000) (50781841/5000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (477496929/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1585651067/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (381842251/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (785843439/2000000000) := imul_nn (381842251/1000000000) (785843439/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1194983453/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (163099673/1250000000) := imul_nn (1194983453/10000000000) (163099673/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (158494451/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (69473029/200000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2559105187/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (22885083/80000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp100 rp101 h1 h2
  have hx5r : (11383554354639790191/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558410999389622177/204800000000000000) := imul_nn (11383554354639790191/512000000000000000) (4558410999389622177/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3548043/1048576) (3573877/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (12917/1048576) (by norm_num) hx5
  have hc5r : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1929279939/2000000000) := cos_encl2 _ (6955/2048) (isub (-2427284511/2500000000) (-1929279939/2000000000) (imul_py (-967813603/1000000000) (-9677401709/10000000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-15501007/5000000000) (15501007/5000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2397268801/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2635902143/10000000000) (-2397268801/10000000000) (imul_py (-629170237/2500000000) (-629122499/2500000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-23844239/2000000000) (23844239/2000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1929279939/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2397268801/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-865651801/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3354794883/10000000000) := imul_px (-865651801/2500000000) (-3354794883/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-940051909/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-833714687/10000000000) := imul_px (-940051909/10000000000) (-833714687/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-36589773/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (118856567/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (809526639/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (126682543/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp102 rp103 h1 h2
  have hx6r : (12673114725843426833/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10149600689394281847/409600000000000000) := imul_nn (12673114725843426833/512000000000000000) (10149600689394281847/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3094497/524288) (3108895/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (7199/524288) (by norm_num) hx6
  have hc6r : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4691380931/5000000000) := cos_encl2 _ (3029/512) (isub (46416501/50000000) (4691380931/5000000000) (imul_nn (1166573887/1250000000) (4666735483/5000000000) pt51.1 hd6.1 (by norm_num)) (imul_nx (-3080681/625000000) (3080681/625000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3461255719/10000000000) := sin_encl2 _ (3029/512) (iadd (-3717909961/10000000000) (-3461255719/10000000000) (imul_py (-897438011/2500000000) (-897353409/2500000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-128157917/10000000000) (128157917/10000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4691380931/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3461255719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (716111181/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2977335097/10000000000) := imul_nn (716111181/2500000000) (2977335097/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1179766041/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-133500149/1250000000) := imul_px (-1179766041/10000000000) (-133500149/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (128586327/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (193511979/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (439287237/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (119864937/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp104 rp105 h1 h2
  have hx7r : (13763422484261622667/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13778503287929716473/512000000000000000) := imul_nn (13763422484261622667/512000000000000000) (13778503287929716473/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1833897/1048576) (1864791/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (15447/1048576) (by norm_num) hx7
  have hc7r : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-70881147/400000000) := cos_encl2 _ (903/512) (isub (-2061401551/10000000000) (-70881147/400000000) (imul_py (-479204777/2500000000) (-958305559/5000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-144582443/10000000000) (144582443/10000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4921404237/5000000000) := sin_encl2 _ (903/512) (iadd (1957053727/2000000000) (4921404237/5000000000) (imul_nn (4906753039/5000000000) (9814571031/10000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-28237443/10000000000) (28237443/10000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-70881147/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4921404237/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-592613923/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-247084179/5000000000) := imul_px (-592613923/10000000000) (-247084179/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (21319007/78125000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (707405277/2500000000) := imul_nn (21319007/78125000) (707405277/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1979112617/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1301011653/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3168120133/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (947135151/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp106 rp107 h1 h2
  have hx8r : (14707890024294866773/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58896022785023230821/2048000000000000000) := imul_nn (14707890024294866773/512000000000000000) (58896022785023230821/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1884083/524288) (1900621/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (8269/524288) (by norm_num) hx8
  have hc8r : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8853477653/10000000000) := cos_encl2 _ (231/64) (isub (-8996821003/10000000000) (-8853477653/10000000000) (imul_py (-22314261/25000000) (-557787141/625000000) pt57.1 hd8.1 (by norm_num)) (imul_nx (-71116603/10000000000) (71116603/10000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4367744003/10000000000) := sin_encl2 _ (231/64) (iadd (-4649854851/10000000000) (-4367744003/10000000000) (imul_py (-2254539919/5000000000) (-563564877/1250000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-140775013/10000000000) (140775013/10000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8853477653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4367744003/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2374363861/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2261834679/10000000000) := imul_px (-2374363861/10000000000) (-2261834679/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-49085993/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1115845687/10000000000) := imul_px (-49085993/400000000) (-1115845687/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-98812811/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (340188627/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (485242577/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2672694917/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp108 rp109 h1 h2
  have hx9r : (3885242358873115933/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62231991703918994853/2048000000000000000) := imul_nn (3885242358873115933/128000000000000000) (62231991703918994853/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1368557/262144) (1377299/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (4371/262144) (by norm_num) hx9
  have hc9r : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5155692143/10000000000) := cos_encl2 _ (5363/1024) (isub (2433206229/5000000000) (5155692143/10000000000) (imul_nn (2505351989/5000000000) (5011400623/10000000000) pt60.1 hd9.1 (by norm_num)) (imul_nx (-450911/31250000) (450911/31250000) pt60.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4284449303/5000000000) := sin_encl2 _ (5363/1024) (iadd (-8737222177/10000000000) (-4284449303/5000000000) (imul_py (-8653661873/10000000000) (-865245891/1000000000) pt60.2 hd9.1 (by norm_num)) (imul_px (-5222519/625000000) (5222519/625000000) pt60.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5155692143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4284449303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1150765987/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1261756819/10000000000) := imul_nn (1150765987/10000000000) (1261756819/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2138267637/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-101314851/500000000) := imul_px (-2138267637/10000000000) (-101314851/500000000) hp9 hs9 (by norm_num)
  have hS9 : (755514743/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (800972723/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-197297329/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (646397897/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp110 rp111 h1 h2
  have hx10r : (1628618436274026703/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32608058794447814487/1024000000000000000) := imul_nn (1628618436274026703/51200000000000000) (32608058794447814487/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (412115/1048576) (449069/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (18477/1048576) (by norm_num) hx10
  have hc10r : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9238980419/10000000000) := cos_encl2 _ (841/2048) (isub (2274217617/2500000000) (9238980419/10000000000) (imul_nn (366688549/400000000) (4584318581/5000000000) pt63.1 hd10.1 (by norm_num)) (imul_px (-70343257/10000000000) (70343257/10000000000) pt63.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1038391127/2500000000) := sin_encl2 _ (841/2048) (iadd (1914911447/5000000000) (1038391127/2500000000) (imul_nn (199569191/500000000) (1996001791/5000000000) pt63.2 hd10.1 (by norm_num)) (imul_px (-80780463/5000000000) (80780463/5000000000) pt63.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9238980419/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1038391127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2007436089/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2113485519/10000000000) := imul_nn (2007436089/10000000000) (2113485519/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (169027903/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (950158789/10000000000) := imul_nn (169027903/2000000000) (950158789/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (172684427/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (743086193/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (323921093/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (798278343/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp112 rp113 h1 h2
  have hx11r : (8480156632248125341/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67915587811493525949/2048000000000000000) := imul_nn (8480156632248125341/256000000000000000) (67915587811493525949/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1792731/1048576) (1831205/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (19237/1048576) (by norm_num) hx11
  have hc11r : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1384381023/10000000000) := cos_encl2 _ (3539/2048) (isub (-218379393/1250000000) (-1384381023/10000000000) (imul_py (-782919919/5000000000) (-1565576329/10000000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-90597653/5000000000) (90597653/5000000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1238171639/1250000000) := sin_encl2 _ (3539/2048) (iadd (9846257749/10000000000) (1238171639/1250000000) (imul_nn (1974996877/2000000000) (2469161619/2500000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-7181659/2500000000) (7181659/2500000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1384381023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1238171639/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-375975721/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-143486601/5000000000) := imul_px (-375975721/10000000000) (-143486601/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2041065333/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2131714297/10000000000) := imul_nn (2041065333/10000000000) (2131714297/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2386975111/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3428457763/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2688907519/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3728270983/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3414835/16777216) := rpow_mid 12 (by norm_num) rp114 rp115 h1 h2
  have hx12r : (17575744733943896599/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70380011041970816439/2048000000000000000) := imul_nn (17575744733943896599/512000000000000000) (70380011041970816439/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1526567/524288) (1546457/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (9945/524288) (by norm_num) hx12
  have hc12r : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2434223971/2500000000) := cos_encl2 _ (3001/1024) (isub (-9818083333/10000000000) (-2434223971/2500000000) (imul_py (-9778369191/10000000000) (-4888305013/5000000000) pt69.1 hd12.1 (by norm_num)) (imul_px (-19857071/5000000000) (19857071/5000000000) pt69.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2279161807/10000000000) := sin_encl2 _ (3001/1024) (iadd (381564309/2000000000) (2279161807/10000000000) (imul_nn (418660669/2000000000) (2093680007/10000000000) pt69.2 hd12.1 (by norm_num)) (imul_nx (-927409/50000000) (927409/50000000) pt69.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2434223971/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2279161807/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1998372949/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-381274221/2000000000) := imul_px (-1998372949/10000000000) (-381274221/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (23345581/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (463900657/10000000000) := imul_nn (23345581/625000000) (463900657/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (194301081/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (761043329/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (612487363/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (104804291/250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3244145/16777216) := rpow_mid 13 (by norm_num) rp116 rp117 h1 h2
  have hx13r : (18141886805318816727/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264706065140840489/204800000000000000) := imul_nn (18141886805318816727/512000000000000000) (7264706065140840489/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1053023/262144) (1063329/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (5153/262144) (by norm_num) hx13
  have hc13r : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6100387549/10000000000) := cos_encl2 _ (8267/2048) (isub (-6408336519/10000000000) (-6100387549/10000000000) (imul_py (-6254966269/10000000000) (-6253757799/10000000000) pt72.1 hd13.1 (by norm_num)) (imul_nx (-613481/40000000) (613481/40000000) pt72.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383890329/500000000) := sin_encl2 _ (8267/2048) (iadd (-317008937/400000000) (-383890329/500000000) (imul_py (-1950567177/2500000000) (-7800761297/10000000000) pt72.2 hd13.1 (by norm_num)) (imul_nx (-122954717/10000000000) (122954717/10000000000) pt72.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6100387549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-383890329/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1239155107/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1133265571/10000000000) := imul_px (-1239155107/10000000000) (-1133265571/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-383117407/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1426301819/10000000000) := imul_px (-383117407/2500000000) (-1426301819/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-170110589/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (388821087/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1529967187/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2765869821/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-139732579/10000000000) (61133493/2000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (21135659987/10000000000) (19125422593/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (-16109016391/10000000000) (-14732452423/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (4886911017/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (5956015057/2500000000) := iadd (4886911017/10000000000) (5956015057/2500000000) (iadd (1312245463/625000000) (38556512651/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1176279837/1000000000) (1344309039/2500000000) hT hS13 (by norm_num)
  have f2 := imul_py (-993984467/10000000000) (-26296311/500000000) hM hI13 (by norm_num)
  have f3 := icmul (-4980526291/2500000000) (-18541923647/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (7305051497/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (26293325787/10000000000) := isub (7305051497/10000000000) (26293325787/10000000000) (isub (-224737443/200000000) (6371220623/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (9739001/250000000) (445321367/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-5298356601/2500000000) (-985178981/500000000) hT hi13 (by norm_num)
  have hY := iadd (-5200966591/2500000000) (-19258258253/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-17137006883/10000000000) (-3913861027/2500000000) hT hr13 (by norm_num)
  have v2 := imul_nx (392233/8000000) (550731273/10000000000) hM hi13 (by norm_num)
  have hYI := isub (-4421934539/2500000000) (-8072867679/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1179199219/5000000000) (-2202148437/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-957466975451/5000000000) (-382118659973/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (19426574707/5000000000) (21608734131/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (54130240173/2500000000) (237290018483/10000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-827868219/1250000000) (-692703971/1250000000) hwi hi13 (by norm_num)
  have hZ := iadd (10494900747/500000000) (46349677343/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5355314651/10000000000) (-880618731/2000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (34063533737/1250000000) (293457811939/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-29881312659/1000000000) (-276911363551/10000000000) g3 g4 (by norm_num)
  have hPR2 : (7930770119/5000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (4463944999/1250000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2692490083/2000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (16681061011/5000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7930770119/5000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2692490083/2000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (41/64) (21/32) (28323/2048) (3244145/16777216) (7930770119/5000000000) (2692490083/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (28323/2048) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28323/2048) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (9816003797486476761/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (9816003797486476761/1024000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3463189/1048576) (3474411/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6775/2048) (5611/1048576) (by norm_num) hx2
  have hc2r : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463169287/2500000000) := cos_encl2 _ (6775/2048) (isub (-9870556527/10000000000) (-2463169287/2500000000) (imul_py (-9861687433/10000000000) (-4930773121/5000000000) pt78.1 hd2.1 (by norm_num)) (imul_nx (-4434547/5000000000) (4434547/5000000000) pt78.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-802324917/5000000000) := sin_encl2 _ (6775/2048) (iadd (-1710214659/10000000000) (-802324917/5000000000) (imul_py (-103590257/625000000) (-1657420381/10000000000) pt78.2 hd2.1 (by norm_num)) (imul_nx (-52770547/10000000000) (52770547/10000000000) pt78.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2463169287/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-802324917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6331321871/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6251773501/10000000000) := imul_px (-6331321871/10000000000) (-6251773501/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1096991791/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1018191011/10000000000) := imul_px (-1096991791/10000000000) (-1018191011/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3668678129/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3748226499/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1096991791/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1018191011/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp96 rp97 h1 h2
  have hx3r : (15557997925960241247/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (15557997925960241247/1024000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688623/262144) (693009/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5397/2048) (2193/262144) (by norm_num) hx3
  have hc3r : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1740876481/2000000000) := cos_encl2 _ (5397/2048) (isub (-878583147/1000000000) (-1740876481/2000000000) (imul_py (-1749051989/2000000000) (-874495393/1000000000) pt79.1 hd3.1 (by norm_num)) (imul_px (-1622861/400000000) (1622861/400000000) pt79.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4922946059/10000000000) := sin_encl2 _ (5397/2048) (iadd (1194114279/2500000000) (4922946059/10000000000) (imul_nn (969923347/2000000000) (121244661/250000000) pt79.2 hd3.1 (by norm_num)) (imul_nx (-73159619/10000000000) (73159619/10000000000) pt79.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1740876481/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4922946059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2173187523/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4232792707/10000000000) := imul_px (-2173187523/5000000000) (-4232792707/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2322709631/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1217697493/5000000000) := imul_nn (2322709631/10000000000) (1217697493/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-677696917/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-7571347/156250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (15321473/125000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (56688159/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp98 rp99 h1 h2
  have hx4r : (19632007594986123717/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (19632007594986123717/1024000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (337981/1048576) (360387/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (341/1024) (11203/1048576) (by norm_num) hx4
  have hc4r : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9485558709/10000000000) := cos_encl2 _ (341/1024) (isub (9415170003/10000000000) (9485558709/10000000000) (imul_nn (4725047331/5000000000) (189012681/200000000) pt80.1 hd4.1 (by norm_num)) (imul_px (-34924659/10000000000) (34924659/10000000000) pt80.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (421230183/1250000000) := sin_encl2 _ (341/1024) (iadd (3167713493/10000000000) (421230183/1250000000) (imul_nn (1634342097/5000000000) (3268870763/10000000000) pt80.2 hd4.1 (by norm_num)) (imul_px (-100970701/10000000000) (100970701/10000000000) pt80.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9485558709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (421230183/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (94768973/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (780545761/2000000000) := imul_nn (94768973/250000000) (780545761/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1275392603/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (86655263/625000000) := imul_nn (1275392603/10000000000) (86655263/625000000) hp4 hs4 (by norm_num)
  have hS4 : (3113062003/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3418162597/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2501110443/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2803688183/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp100 rp101 h1 h2
  have hx5r : (45584109993844588941/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (45584109993844588941/2048000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786849/524288) (1799711/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7005/2048) (6431/524288) (by norm_num) hx5
  have hc5r : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4789666759/5000000000) := cos_encl2 _ (7005/2048) (isub (-2411893591/2500000000) (-4789666759/5000000000) (imul_py (-4806907781/5000000000) (-60081827/62500000) pt81.1 hd5.1 (by norm_num)) (imul_nx (-16879401/5000000000) (16879401/5000000000) pt81.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-82314327/312500000) := sin_encl2 _ (7005/2048) (iadd (-2870114693/10000000000) (-82314327/312500000) (imul_py (-1376095051/5000000000) (-550396611/2000000000) pt81.2 hd5.1 (by norm_num)) (imul_nx (-117924591/10000000000) (117924591/10000000000) pt81.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4789666759/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-82314327/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-430081439/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3331470817/10000000000) := imul_px (-430081439/1250000000) (-3331470817/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-102358003/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-45803233/500000000) := imul_px (-102358003/1000000000) (-45803233/500000000) hp5 hs5 (by norm_num)
  have hS5 : (-327589509/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4334589/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1477530413/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1887623523/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp102 rp103 h1 h2
  have hx6r : (50748003446919748083/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (50748003446919748083/2048000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6217783/1048576) (6246345/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3043/512) (14281/1048576) (by norm_num) hx6
  have hc6r : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4736761837/5000000000) := cos_encl2 _ (3043/512) (isub (9381855933/10000000000) (4736761837/5000000000) (imul_nn (47136263/50000000) (9428127007/10000000000) pt82.1 hd6.1 (by norm_num)) (imul_nx (-45396667/10000000000) (45396667/10000000000) pt82.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-64090301/200000000) := sin_encl2 _ (3043/512) (iadd (-108176109/312500000) (-64090301/200000000) (imul_py (-3333229839/10000000000) (-3332920699/10000000000) pt82.2 hd6.1 (by norm_num)) (imul_px (-128405649/10000000000) (128405649/10000000000) pt82.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4736761837/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-64090301/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2894854971/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3006135607/10000000000) := imul_nn (2894854971/10000000000) (3006135607/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-219689021/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-494390789/5000000000) := imul_px (-219689021/2000000000) (-494390789/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1283632731/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3092827387/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (94771327/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (179768389/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp104 rp105 h1 h2
  have hx7r : (55114013151667176417/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (55114013151667176417/2048000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1864451/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (459/256) (15613/1048576) (by norm_num) hx7
  have hc7r : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-514502497/2500000000) := cos_encl2 _ (459/256) (isub (-18789833/80000000) (-514502497/2500000000) (imul_py (-275436461/1250000000) (-88129897/400000000) pt83.1 hd7.1 (by norm_num)) (imul_px (-145237437/10000000000) (145237437/10000000000) pt83.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4893509983/5000000000) := sin_encl2 _ (459/256) (iadd (2430079989/2500000000) (4893509983/5000000000) (imul_nn (2438282331/2500000000) (4877105299/5000000000) pt83.2 hd7.1 (by norm_num)) (imul_nx (-4101171/1250000000) (4101171/1250000000) pt83.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-514502497/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4893509983/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-675215161/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-286960203/5000000000) := imul_px (-675215161/10000000000) (-286960203/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2710720559/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (351697871/1250000000) := imul_nn (2710720559/10000000000) (351697871/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (1892050301/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2518906981/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3089805867/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3712424913/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp106 rp107 h1 h2
  have hx8r : (58896022784971513023/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (58896022784971513023/2048000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3800759/1048576) (3834185/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (233/64) (16713/1048576) (by norm_num) hx8
  have hc8r : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8703066281/10000000000) := cos_encl2 _ (233/64) (isub (-4428369891/5000000000) (-8703066281/10000000000) (imul_py (-548778793/625000000) (-70234763/80000000) pt84.1 hd8.1 (by norm_num)) (imul_nx (-38139547/5000000000) (38139547/5000000000) pt84.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4645203639/10000000000) := sin_encl2 _ (233/64) (iadd (-492571083/1000000000) (-4645203639/10000000000) (imul_py (-149555037/312500000) (-957030657/2000000000) pt84.2 hd8.1 (by norm_num)) (imul_nx (-69974823/5000000000) (69974823/5000000000) pt84.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8703066281/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4645203639/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2337394827/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1111704231/5000000000) := imul_px (-2337394827/10000000000) (-1111704231/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-129995137/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-296682363/2500000000) := imul_px (-129995137/1000000000) (-296682363/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-222672263/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (295498519/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1789854497/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2525695461/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp108 rp109 h1 h2
  have hx9r : (15557997925966812183/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (15557997925966812183/512000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5508985/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5397/1024) (17543/1048576) (by norm_num) hx9
  have hc9r : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (271891481/500000000) := cos_encl2 _ (5397/1024) (isub (1030651561/2000000000) (271891481/500000000) (imul_nn (2647586563/5000000000) (5295914299/10000000000) pt85.1 hd9.1 (by norm_num)) (imul_nx (-141915321/10000000000) (141915321/10000000000) pt85.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1049092399/1250000000) := sin_encl2 _ (5397/1024) (iadd (-8571130899/10000000000) (-1049092399/1250000000) (imul_py (-4241264309/5000000000) (-8481341473/10000000000) pt85.2 hd9.1 (by norm_num)) (imul_px (-88602281/10000000000) (88602281/10000000000) pt85.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (271891481/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1049092399/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (609298313/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (665402279/5000000000) := imul_nn (609298313/5000000000) (665402279/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2097619981/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1984640407/10000000000) := imul_px (-2097619981/10000000000) (-1984640407/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (7732521/100000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1626303077/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-76941371/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (270527527/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp110 rp111 h1 h2
  have hx10r : (6521611758884385453/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (6521611758884385453/204800000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (448661/1048576) (485227/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (57/128) (18283/1048576) (by norm_num) hx10
  have hc10r : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1819972993/2000000000) := cos_encl2 _ (57/128) (isub (2237071317/2500000000) (1819972993/2000000000) (imul_nn (22558473/25000000) (9024761033/10000000000) pt86.1 hd10.1 (by norm_num)) (imul_px (-18775983/2500000000) (18775983/2500000000) pt86.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2232377617/5000000000) := sin_encl2 _ (57/128) (iadd (4149388511/10000000000) (2232377617/5000000000) (imul_nn (4306744493/10000000000) (1076849813/2500000000) pt86.2 hd10.1 (by norm_num)) (imul_px (-78677991/5000000000) (78677991/5000000000) pt86.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1819972993/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2232377617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (493661827/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (16262983/78125000) := imul_nn (493661827/2500000000) (16262983/78125000) hp10 hc10 (by norm_num)
  have hi10 : (457829551/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1021345983/10000000000) := imul_nn (457829551/5000000000) (1021345983/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (171743713/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3707964901/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (303946809/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1562401037/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp112 rp113 h1 h2
  have hx11r : (33957793905720861591/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33994961282475151551/1024000000000000000) := imul_nn (33957793905720861591/1024000000000000000) (33994961282475151551/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (915395/524288) (934461/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3613/2048) (9533/524288) (by norm_num) hx11
  have hc11r : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-871427299/5000000000) := cos_encl2 _ (3613/2048) (isub (-16406641/78125000) (-871427299/5000000000) (imul_py (-1921611151/10000000000) (-384258699/2000000000) pt87.1 hd11.1 (by norm_num)) (imul_px (-178438897/10000000000) (178438897/10000000000) pt87.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4924287049/5000000000) := sin_encl2 _ (3613/2048) (iadd (9777071473/10000000000) (4924287049/5000000000) (imul_nn (9812011657/10000000000) (4906816957/5000000000) pt87.2 hd11.1 (by norm_num)) (imul_nx (-4367523/1250000000) (4367523/1250000000) pt87.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-871427299/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4924287049/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-112986827/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-361282447/10000000000) := imul_px (-112986827/2500000000) (-361282447/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2026723467/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1059745351/5000000000) := imul_nn (2026723467/10000000000) (1059745351/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (22959521/100000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1673341227/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (526923417/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3681891739/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3414835/16777216) := rpow_mid 12 (by norm_num) rp114 rp115 h1 h2
  have hx12r : (70380011041918985349/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35228521574057136061/1024000000000000000) := imul_nn (70380011041918985349/2048000000000000000) (35228521574057136061/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3092575/1048576) (3132321/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6079/2048) (19873/1048576) (by norm_num) hx12
  have hc12r : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9815702521/10000000000) := cos_encl2 _ (6079/2048) (isub (-9882843727/10000000000) (-9815702521/10000000000) (imul_py (-197003153/200000000) (-4924194299/5000000000) pt88.1 hd12.1 (by norm_num)) (imul_px (-32686077/10000000000) (32686077/10000000000) pt88.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1911327061/10000000000) := sin_encl2 _ (6079/2048) (iadd (76882483/500000000) (1911327061/10000000000) (imul_nn (172433349/1000000000) (1724643231/10000000000) pt88.2 hd12.1 (by norm_num)) (imul_nx (-18668383/1000000000) (18668383/1000000000) pt88.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9815702521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1911327061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2011554281/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1921800529/10000000000) := imul_px (-2011554281/10000000000) (-1921800529/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (301053941/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (194515781/5000000000) := imul_nn (301053941/10000000000) (194515781/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (284397819/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (56995277/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1467835513/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4070923301/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3244145/16777216) := rpow_mid 13 (by norm_num) rp116 rp117 h1 h2
  have hx13r : (72647060651356545477/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3636328704074487011/102400000000000000) := imul_nn (72647060651356545477/2048000000000000000) (3636328704074487011/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4253301/1048576) (4294027/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8347/2048) (20363/1048576) (by norm_num) hx13
  have hc13r : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-578822941/1000000000) := cos_encl2 _ (8347/2048) (isub (-6101641689/10000000000) (-578822941/1000000000) (imul_py (-5945496097/10000000000) (-2972187501/5000000000) pt89.1 hd13.1 (by norm_num)) (imul_nx (-19518199/1250000000) (19518199/1250000000) pt89.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7923613571/10000000000) := sin_encl2 _ (8347/2048) (iadd (-4078024433/5000000000) (-7923613571/10000000000) (imul_py (-8040589293/10000000000) (-1004884143/1250000000) pt89.2 hd13.1 (by norm_num)) (imul_nx (-115459573/10000000000) (115459573/10000000000) pt89.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-578822941/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7923613571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-7374067/62500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-33602379/312500000) := imul_px (-7374067/62500000) (-33602379/312500000) hp13 hc13 (by norm_num)
  have hi13 : (-315420689/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-294393049/2000000000) := imul_px (-315420689/2000000000) (-294393049/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-895452901/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (349605797/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1358567581/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (324869757/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3093727/16777216) := rpow_mid 14 (by norm_num) rp118 rp119 h1 h2
  have hx14r : (934325259333329817/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4676739470246023363/128000000000000000) := imul_nn (934325259333329817/25600000000000000) (4676739470246023363/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5327857/1048576) (5369871/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10447/2048) (21007/1048576) (by norm_num) hx14
  have hc14r : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (993778817/2500000000) := cos_encl2 _ (10447/2048) (isub (180178263/500000000) (993778817/2500000000) (imul_nn (473620001/1250000000) (94743013/250000000) pt90.1 hd14.1 (by norm_num)) (imul_nx (-46348687/2500000000) (46348687/2500000000) pt90.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1147037681/1250000000) := sin_encl2 _ (10447/2048) (iadd (-1166250477/1250000000) (-1147037681/1250000000) (imul_py (-370163247/400000000) (-9252224089/10000000000) pt90.2 hd14.1 (by norm_num)) (imul_px (-75922641/10000000000) (75922641/10000000000) pt90.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (993778817/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1147037681/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (637654659/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (733013239/10000000000) := imul_nn (637654659/10000000000) (733013239/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1720457359/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1623756183/10000000000) := imul_px (-1720457359/10000000000) (-1623756183/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-128899121/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (270654759/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-180944889/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (975201873/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-389066217/10000000000) (23161561/2500000000) hM hS14 (by norm_num)
  have e2 := imul_px (-5010265023/10000000000) (540056131/400000000) hT hI14 (by norm_num)
  have e3 := icmul (4463582613/5000000000) (5131092673/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (1763916993/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (4771246973/2000000000) := iadd (1763916993/5000000000) (4771246973/2000000000) (iadd (-134983281/250000000) (13594049519/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3569146169/10000000000) (599542581/400000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-175231587/5000000000) (130054139/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-12043201513/5000000000) (-11366293281/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (9516693127/5000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (1577017229/400000000) := isub (9516693127/5000000000) (1577017229/400000000) (isub (-924800077/2500000000) (15339027699/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-263426633/10000000000) (-219193789/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-11909630849/5000000000) (-22455882017/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-24082688331/10000000000) (-11337537903/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1763700479/2000000000) (10148367861/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (558166187/10000000000) (154572341/2500000000) hM hi14 (by norm_num)
  have hYI := isub (8200213031/10000000000) (4795100837/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1179199219/5000000000) (-2202148437/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-959561467171/5000000000) (-19147777009/100000000) hm hsq (by norm_num)
  have hwi := imul_nn (7779144287/2000000000) (10816192627/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-28134850363/2000000000) (-3815521631/312500000) hw hr14 (by norm_num)
  have g2 := imul_px (-7443519281/10000000000) (-6315716817/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-18514721387/1250000000) (-128412409009/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1240101899/5000000000) (3171364957/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (31091321309/1000000000) (165088458761/5000000000) hw hi14 (by norm_num)
  have hZI := isub (-81924178431/2500000000) (-307741848133/10000000000) g3 g4 (by norm_num)
  have hPR2 : (13983718489/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (17566609727/5000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (614385487/500000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (6698705499/2000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13983718489/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (614385487/500000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (41/64) (21/32) (14177/1024) (3093727/16777216) (13983718489/10000000000) (614385487/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (14177/1024) ≤ t) (h4 : t ≤ (28385/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14177/1024) ≤ t ∧ t ≤ (28385/2048) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (4913373789392570739/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1967498272021927309/204800000000000000) := imul_nn (4913373789392570739/512000000000000000) (1967498272021927309/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (868477/262144) (871299/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1699/512) (1411/262144) (by norm_num) hx2
  have hc2r : (-9853639081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-196691327/200000000) := cos_encl2 _ (1699/512) (isub (-9853639081/10000000000) (-196691327/200000000) (imul_py (-9844174017/10000000000) (-4922015707/5000000000) pt120.1 hd2.1 (by norm_num)) (imul_nx (-1183133/1250000000) (1183133/1250000000) pt120.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-362292533/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170546391/1000000000) := sin_encl2 _ (1699/512) (iadd (-362292533/2000000000) (-170546391/1000000000) (imul_py (-70339041/400000000) (-35169011/200000000) pt120.2 hd2.1 (by norm_num)) (imul_nx (-662333/125000000) (662333/125000000) pt120.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9853639081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-196691327/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-362292533/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-170546391/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-798661979/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3154116787/5000000000) := imul_px (-798661979/1250000000) (-3154116787/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1174588471/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-68371499/625000000) := imul_px (-1174588471/10000000000) (-68371499/625000000) hp2 hs2 (by norm_num)
  have hS2 : (451338021/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1845883213/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1174588471/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-68371499/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (7787513208217291253/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6236821962773907323/409600000000000000) := imul_nn (7787513208217291253/512000000000000000) (6236821962773907323/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2771871/1048576) (2789473/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5431/2048) (8801/1048576) (by norm_num) hx3
  have hc3r : (-4432023339/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8784772803/10000000000) := cos_encl2 _ (5431/2048) (isub (-4432023339/5000000000) (-8784772803/10000000000) (imul_py (-4412282579/5000000000) (-8824254323/10000000000) pt121.1 hd3.1 (by norm_num)) (imul_px (-493519/125000000) (493519/125000000) pt121.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (462970701/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778006929/10000000000) := sin_encl2 _ (5431/2048) (iadd (462970701/1000000000) (4778006929/10000000000) (imul_nn (1175943531/2500000000) (940787963/2000000000) pt121.2 hd3.1 (by norm_num)) (imul_nx (-37033557/5000000000) (37033557/5000000000) pt121.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4432023339/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8784772803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (462970701/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4778006929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-178439643/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4345848701/10000000000) := imul_px (-178439643/400000000) (-4345848701/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2290327439/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (300577251/1250000000) := imul_nn (2290327439/10000000000) (300577251/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-850286907/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-26163291/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (139467371/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (163834253/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (9826747578791733783/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (393499654404133403/20480000000000000) := imul_nn (9826747578791733783/512000000000000000) (393499654404133403/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (22499/65536) (23901/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (725/2048) (701/65536) (by norm_num) hx4
  have hc4r : (9342306193/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (294281323/312500000) := cos_encl2 _ (725/2048) (isub (9342306193/10000000000) (294281323/312500000) (imul_nn (9379385967/10000000000) (4689961281/5000000000) pt122.1 hd4.1 (by norm_num)) (imul_px (-18539887/5000000000) (18539887/5000000000) pt122.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3366032271/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3566893601/10000000000) := sin_encl2 _ (725/2048) (iadd (3366032271/10000000000) (3566893601/10000000000) (imul_nn (173318189/500000000) (866640523/2500000000) pt122.2 hd4.1 (by norm_num)) (imul_px (-100331509/10000000000) (100331509/10000000000) pt122.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9342306193/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (294281323/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3366032271/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3566893601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (960946587/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (791872643/2000000000) := imul_nn (960946587/2500000000) (791872643/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1384915953/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (59987783/400000000) := imul_nn (1384915953/10000000000) (59987783/400000000) hp4 hs4 (by norm_num)
  have hS4 : (2993499441/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (165264047/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2500654921/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2810368599/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (22817001284565008559/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913677902889343823/40960000000000000) := imul_nn (22817001284565008559/1024000000000000000) (913677902889343823/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3599353/1048576) (3624967/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7055/2048) (12807/1048576) (by norm_num) hx5
  have hc5r : (-4790117973/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9506582403/10000000000) := cos_encl2 _ (7055/2048) (isub (-4790117973/5000000000) (-9506582403/10000000000) (imul_py (-9543765097/10000000000) (-2385763313/2500000000) pt123.1 hd5.1 (by norm_num)) (imul_nx (-36470849/10000000000) (36470849/10000000000) pt123.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-620524731/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2869271429/10000000000) := sin_encl2 _ (7055/2048) (iadd (-620524731/2000000000) (-2869271429/10000000000) (imul_py (-373257363/1250000000) (-149291809/500000000) pt123.2 hd5.1 (by norm_num)) (imul_nx (-116564751/10000000000) (116564751/10000000000) pt123.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4790117973/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9506582403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-620524731/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2869271429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3503645383/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3390366173/10000000000) := imul_px (-3503645383/10000000000) (-3390366173/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1134679053/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-511639219/5000000000) := imul_px (-1134679053/10000000000) (-511639219/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-255072971/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-85085233/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (341493967/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1787090161/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (25401773995232894417/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2034363701362544153/81920000000000000) := imul_nn (25401773995232894417/1024000000000000000) (2034363701362544153/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1561445/262144) (1568667/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12227/2048) (3611/262144) (by norm_num) hx6
  have hc6r : (2367729617/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778321483/5000000000) := cos_encl2 _ (12227/2048) (isub (2367729617/2500000000) (4778321483/5000000000) (imul_nn (594583087/625000000) (4757116021/5000000000) pt124.1 hd6.1 (by norm_num)) (imul_nx (-10602731/2500000000) (10602731/2500000000) pt124.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-50154983/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1473756077/5000000000) := sin_encl2 _ (12227/2048) (iadd (-50154983/156250000) (-1473756077/5000000000) (imul_py (-615772317/2000000000) (-3078569481/10000000000) pt124.2 hd6.1 (by norm_num)) (imul_px (-131057327/10000000000) (131057327/10000000000) pt124.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2367729617/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4778321483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-50154983/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1473756077/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (30053061/100000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (124744387/400000000) := imul_nn (30053061/100000000) (124744387/400000000) hp6 hc6 (by norm_num)
  have hi6 : (-523744803/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-58456423/625000000) := imul_px (-523744803/5000000000) (-58456423/625000000) hp6 hs6 (by norm_num)
  have hS6 : (1247580079/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1516762221/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (159243131/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (851787393/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (27587168183143931083/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2761732979048017527/102400000000000000) := imul_nn (27587168183143931083/1024000000000000000) (2761732979048017527/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (473917/262144) (481731/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3733/2048) (3907/262144) (by norm_num) hx7
  have hc7r : (-527467307/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7338721/31250000) := cos_encl2 _ (3733/2048) (isub (-527467307/2000000000) (-7338721/31250000) (imul_py (-2493002071/10000000000) (-38948831/156250000) pt125.1 hd7.1 (by norm_num)) (imul_px (-1127613/78125000) (1127613/78125000) pt125.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (602876949/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860709143/5000000000) := sin_encl2 _ (3733/2048) (iadd (602876949/625000000) (4860709143/5000000000) (imul_nn (9683186943/10000000000) (9684262527/10000000000) pt125.2 hd7.1 (by norm_num)) (imul_nx (-37155759/10000000000) (37155759/10000000000) pt125.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-527467307/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-7338721/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (602876949/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4860709143/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-4884943/62500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-84389647/1250000000) := imul_px (-4884943/62500000) (-84389647/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (2773048487/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1440501007/5000000000) := imul_nn (2773048487/10000000000) (1440501007/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (856784639/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1179203633/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3091534749/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3732789407/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp58 rp59 h1 h2
  have hx8r : (29480242736381779477/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11804989632121487179/409600000000000000) := imul_nn (29480242736381779477/1024000000000000000) (11804989632121487179/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (59909/16384) (60427/16384) hx8r (by norm_num)
  have hd8 := dtrig _ (7521/2048) (259/16384) (by norm_num) hx8
  have hc8r : (-8704192693/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-427153723/500000000) := cos_encl2 _ (7521/2048) (isub (-8704192693/10000000000) (-427153723/500000000) (imul_py (-2156043091/2500000000) (-8623094789/10000000000) pt126.1 hd8.1 (by norm_num)) (imul_nx (-80020329/10000000000) (80020329/10000000000) pt126.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-81223637/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1231254157/2500000000) := sin_encl2 _ (7521/2048) (iadd (-81223637/156250000) (-1231254157/2500000000) (imul_py (-5061980941/10000000000) (-1012269691/2000000000) pt126.2 hd8.1 (by norm_num)) (imul_nx (-136331827/10000000000) (136331827/10000000000) pt126.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8704192693/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-427153723/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-81223637/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1231254157/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1186499213/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2254612417/10000000000) := imul_px (-1186499213/5000000000) (-2254612417/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-283440141/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1299766693/10000000000) := imul_px (-283440141/2000000000) (-1299766693/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-164857287/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (103794849/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (418583511/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1216511357/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp61 rp62 h1 h2
  have hx9r : (7787513208220580317/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12473643925542779147/409600000000000000) := imul_nn (7787513208220580317/256000000000000000) (12473643925542779147/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5543743/1048576) (5578945/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5431/1024) (17601/1048576) (by norm_num) hx9
  have hc9r : (5434449721/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (228557801/400000000) := cos_encl2 _ (5431/1024) (isub (5434449721/10000000000) (228557801/400000000) (imul_nn (2786902351/5000000000) (1393647511/2500000000) pt127.1 hd9.1 (by norm_num)) (imul_nx (-139354981/10000000000) (139354981/10000000000) pt127.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8395617639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4103651069/5000000000) := sin_encl2 _ (5431/1024) (iadd (-8395617639/10000000000) (-4103651069/5000000000) (imul_py (-8302044679/10000000000) (-4150437549/5000000000) pt127.2 hd9.1 (by norm_num)) (imul_px (-584831/62500000) (584831/62500000) pt127.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5434449721/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (228557801/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8395617639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4103651069/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (332493943/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1447220753/10000000000) := imul_nn (332493943/2500000000) (1447220753/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2126431393/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2008577419/10000000000) := imul_px (-2126431393/10000000000) (-2008577419/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (10477291/156250000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (775507801/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-452097349/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (84889059/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (3264374886336332047/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6535887786466131513/204800000000000000) := imul_nn (3264374886336332047/102400000000000000) (6535887786466131513/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (242413/524288) (260883/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (983/2048) (9235/524288) (by norm_num) hx10
  have hc10r : (2196831741/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790275167/2000000000) := cos_encl2 _ (983/2048) (isub (2196831741/2500000000) (1790275167/2000000000) (imul_nn (8868663381/10000000000) (4435019709/5000000000) pt128.1 hd10.1 (by norm_num)) (imul_px (-81336417/10000000000) (81336417/10000000000) pt128.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4460662059/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4773858623/10000000000) := sin_encl2 _ (983/2048) (iadd (4460662059/10000000000) (4773858623/10000000000) (imul_nn (577112771/1250000000) (2308809257/5000000000) pt128.2 hd10.1 (by norm_num)) (imul_px (-156240109/10000000000) (156240109/10000000000) pt128.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2196831741/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1790275167/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4460662059/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4773858623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2010163811/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (265338357/1250000000) := imul_nn (2010163811/10000000000) (265338357/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (255102077/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1132060883/10000000000) := imul_nn (255102077/2500000000) (1132060883/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (536142087/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1836861229/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (568310959/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (778253089/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp67 rp68 h1 h2
  have hx11r : (16997480641224610909/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13612851463681416051/409600000000000000) := imul_nn (16997480641224610909/512000000000000000) (13612851463681416051/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1868567/1048576) (1906921/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3687/2048) (19177/1048576) (by norm_num) hx11
  have hc11r : (-2452964957/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2096402437/10000000000) := cos_encl2 _ (3687/2048) (isub (-2452964957/10000000000) (-2096402437/10000000000) (imul_py (-2274873919/10000000000) (-90979739/400000000) pt129.1 hd11.1 (by norm_num)) (imul_px (-89045519/5000000000) (89045519/5000000000) pt129.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2423644363/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2444853637/2500000000) := sin_encl2 _ (3687/2048) (iadd (2423644363/2500000000) (2444853637/2500000000) (imul_nn (486809087/500000000) (486890513/500000000) pt129.2 hd11.1 (by norm_num)) (imul_nx (-650067/156250000) (650067/156250000) pt129.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2452964957/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2096402437/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2423644363/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2444853637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-274025643/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-56395211/1250000000) := imul_px (-274025643/5000000000) (-56395211/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2086346521/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2184956087/10000000000) := imul_nn (2086346521/10000000000) (2184956087/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2132659149/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (322256077/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (66366437/250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (748292453/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp70 rp71 h1 h2
  have hx12r : (35228521574031192151/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14106815050851545561/409600000000000000) := imul_nn (35228521574031192151/1024000000000000000) (14106815050851545561/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3132015/1048576) (3171729/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1539/512) (19857/1048576) (by norm_num) hx12
  have hc12r : (-1986729767/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9880622039/10000000000) := cos_encl2 _ (1539/512) (isub (-1986729767/2000000000) (-9880622039/10000000000) (imul_py (-9908023727/10000000000) (-9906247147/10000000000) pt130.1 hd12.1 (by norm_num)) (imul_px (-6406277/2500000000) (6406277/2500000000) pt130.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (291324209/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (19259977/125000000) := sin_encl2 _ (1539/512) (iadd (291324209/2500000000) (19259977/125000000) (imul_nn (1352926181/10000000000) (270633763/2000000000) pt130.2 hd12.1 (by norm_num)) (imul_nx (-37525869/2000000000) (37525869/2000000000) pt130.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1986729767/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9880622039/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (291324209/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (19259977/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2101942387/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2011099133/10000000000) := imul_px (-2101942387/10000000000) (-2011099133/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (118592101/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (65206029/2000000000) := imul_nn (118592101/5000000000) (65206029/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (15358381/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1211461637/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1445920841/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (406749241/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13r : (36363287040718912023/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1456121750231421511/40960000000000000) := imul_nn (36363287040718912023/1024000000000000000) (1456121750231421511/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4294015/1048576) (4335233/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8427/2048) (20609/1048576) (by norm_num) hx13
  have hc13r : (-1447357457/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5463393293/10000000000) := cos_encl2 _ (8427/2048) (isub (-1447357457/2500000000) (-5463393293/10000000000) (imul_py (-5626954971/10000000000) (-112517363/200000000) pt131.1 hd13.1 (by norm_num)) (imul_nx (-162474857/10000000000) (162474857/10000000000) pt131.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2094309047/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4077226047/5000000000) := sin_encl2 _ (8427/2048) (iadd (-2094309047/2500000000) (-4077226047/5000000000) (imul_py (-8266642473/10000000000) (-8265045809/10000000000) pt131.2 hd13.1 (by norm_num)) (imul_nx (-22118743/2000000000) (22118743/2000000000) pt131.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1447357457/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5463393293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2094309047/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4077226047/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-233051279/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-528216741/5000000000) := imul_px (-233051279/2000000000) (-528216741/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1686112161/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1576792253/10000000000) := imul_px (-1686112161/10000000000) (-1576792253/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1134539633/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (31005631/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1205729521/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2490700157/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp76 rp77 h1 h2
  have hx14r : (467673947024277683/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1872741057528861863/51200000000000000) := imul_nn (467673947024277683/12800000000000000) (1872741057528861863/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5369859/1048576) (5411837/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10529/2048) (20989/1048576) (by norm_num) hx14
  have hc14r : (198711259/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2169579973/5000000000) := cos_encl2 _ (10529/2048) (isub (198711259/500000000) (2169579973/5000000000) (imul_nn (2078138079/5000000000) (519638621/1250000000) pt132.1 hd14.1 (by norm_num)) (imul_nx (-91025489/5000000000) (91025489/5000000000) pt132.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9178179597/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-563120913/625000000) := sin_encl2 _ (10529/2048) (iadd (-9178179597/10000000000) (-563120913/625000000) (imul_py (-9094968117/10000000000) (-1136643261/1250000000) pt132.2 hd14.1 (by norm_num)) (imul_px (-2080287/250000000) (2080287/250000000) pt132.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (198711259/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2169579973/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9178179597/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-563120913/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (732847921/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (833826987/10000000000) := imul_nn (732847921/10000000000) (833826987/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-440927157/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1661433751/10000000000) := imul_px (-440927157/2500000000) (-1661433751/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-6276433/156250000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (494427571/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-557979107/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (414633203/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp92 rp93 h1 h2
  have hx15r : (38392027701012718967/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60053128873680943/1600000000000000) := imul_nn (38392027701012718967/1024000000000000000) (60053128873680943/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6371225/1048576) (6414439/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6243/1024) (21607/1048576) (by norm_num) hx15
  have hc15r : (9786286593/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4932395421/5000000000) := cos_encl2 _ (6243/1024) (isub (9786286593/10000000000) (4932395421/5000000000) (imul_nn (9824495603/10000000000) (1228322729/1250000000) pt133.1 hd15.1 (by norm_num)) (imul_nx (-3820901/1000000000) (3820901/1000000000) pt133.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-82269979/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1651381909/10000000000) := sin_encl2 _ (6243/1024) (iadd (-82269979/400000000) (-1651381909/10000000000) (imul_py (-1854262527/10000000000) (-1853868857/10000000000) pt133.2 hd15.1 (by norm_num)) (imul_px (-50621737/2500000000) (50621737/2500000000) pt133.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9786286593/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4932395421/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-82269979/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1651381909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (431642479/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1815646151/10000000000) := imul_nn (431642479/2500000000) (1815646151/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-378551287/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-145674577/5000000000) := imul_px (-378551287/10000000000) (-145674577/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (331219551/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2804501293/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-468265197/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (134479313/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2840077/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 16 (by norm_num) rp135 rp136 h1 h2
  have hx16r : (19653495157590031517/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3934996544040079413/102400000000000000) := imul_nn (19653495157590031517/512000000000000000) (3934996544040079413/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (719787/1048576) (763989/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1449/2048) (22101/1048576) (by norm_num) hx16
  have hc16r : (3730542371/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3868377533/5000000000) := cos_encl2 _ (1449/2048) (isub (3730542371/5000000000) (3868377533/5000000000) (imul_nn (7598075861/10000000000) (7599763947/10000000000) pt134.1 hd16.1 (by norm_num)) (imul_px (-136991119/10000000000) (136991119/10000000000) pt134.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1584470411/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6659688159/10000000000) := sin_encl2 _ (1449/2048) (iadd (1584470411/2500000000) (6659688159/10000000000) (imul_nn (1299612611/2000000000) (1624876687/2500000000) pt134.2 hd16.1 (by norm_num)) (imul_px (-160181411/10000000000) (160181411/10000000000) pt134.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3730542371/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3868377533/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1584470411/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6659688159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1263025711/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (42739969/312500000) := imul_nn (1263025711/10000000000) (42739969/312500000) hp16 hc16 (by norm_num)
  have hi16 : (107288789/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (588639269/5000000000) := imul_nn (107288789/1000000000) (588639269/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (517580783/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4172180301/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (17044687/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (171519579/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1365945/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1427775/8388608) := rpow_mid 17 (by norm_num) rp138 rp139 h1 h2
  have hx17r : (10041616394667911963/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16084152154212219147/409600000000000000) := imul_nn (10041616394667911963/256000000000000000) (16084152154212219147/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (800001/524288) (822527/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3169/2048) (11263/524288) (by norm_num) hx17
  have hc17r : (4872311/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (44907471/1000000000) := cos_encl2 _ (3169/2048) (isub (4872311/2500000000) (44907471/1000000000) (imul_nn (234254943/10000000000) (234309011/10000000000) pt137.1 hd17.1 (by norm_num)) (imul_px (-214765699/10000000000) (214765699/10000000000) pt137.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4994957101/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500572031/2500000000) := sin_encl2 _ (3169/2048) (iadd (4994957101/5000000000) (2500572031/2500000000) (imul_nn (4997473869/5000000000) (2499313647/2500000000) pt137.2 hd17.1 (by norm_num)) (imul_px (-78649/156250000) (78649/156250000) pt137.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (4872311/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (44907471/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4994957101/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2500572031/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (1586749/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (19108583/2500000000) := imul_nn (1586749/5000000000) (19108583/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (813345513/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (851214941/5000000000) := imul_nn (813345513/5000000000) (851214941/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2591077413/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4248614633/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (881524261/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (427203209/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2633665/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2755339/16777216) := rpow_mid 18 (by norm_num) rp141 rp142 h1 h2
  have hx18r : (5122100051460073831/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (820432023479080481/20480000000000000) := imul_nn (5122100051460073831/128000000000000000) (820432023479080481/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2429855/1048576) (2476129/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4791/2048) (23137/1048576) (by norm_num) hx18
  have hc18r : (-1421926081/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3395339827/5000000000) := cos_encl2 _ (4791/2048) (isub (-1421926081/2000000000) (-3395339827/5000000000) (imul_py (-6951001091/10000000000) (-868663621/1250000000) pt140.1 hd18.1 (by norm_num)) (imul_px (-79314657/5000000000) (79314657/5000000000) pt140.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (14068009/20000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835626133/2500000000) := sin_encl2 _ (4791/2048) (iadd (14068009/20000000) (1835626133/2500000000) (imul_nn (718737947/1000000000) (3594564781/5000000000) pt140.2 hd18.1 (by norm_num)) (imul_nx (-15337497/1000000000) (15337497/1000000000) pt140.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1421926081/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3395339827/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (14068009/20000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1835626133/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-36488179/312500000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-532995919/5000000000) := imul_px (-36488179/312500000) (-532995919/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (138023581/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1205866879/10000000000) := imul_nn (138023581/1250000000) (1205866879/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (284691137/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (636524559/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (286723717/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4623492551/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2544005/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1331893/8388608) := rpow_mid 19 (by norm_num) rp144 rp145 h1 h2
  have hx19r : (41743311407629279323/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2089447510591620809/51200000000000000) := imul_nn (41743311407629279323/1024000000000000000) (2089447510591620809/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1607133/524288) (1630755/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1581/512) (11811/524288) (by norm_num) hx19
  have hc19r : (-4998837971/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9970958081/10000000000) := cos_encl2 _ (1581/512) (isub (-4998837971/5000000000) (-9970958081/10000000000) (imul_py (-4992791963/5000000000) (-9983050097/10000000000) pt143.1 hd19.1 (by norm_num)) (imul_px (-755751/625000000) (755751/625000000) pt143.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (311673813/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (761714391/10000000000) := sin_encl2 _ (1581/512) (iadd (311673813/10000000000) (761714391/10000000000) (imul_nn (268313/5000000) (134190551/2500000000) pt143.2 hd19.1 (by norm_num)) (imul_nx (-224952187/10000000000) (224952187/10000000000) pt143.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4998837971/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9970958081/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (311673813/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (761714391/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1587371183/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-755970693/5000000000) := imul_px (-1587371183/10000000000) (-755970693/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (47260507/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (24188091/2000000000) := imul_nn (47260507/10000000000) (24188091/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-81957749/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (1670681409/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2914497677/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2372216503/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-626505529/10000000000) (7683539/1250000000) hM hS19 (by norm_num)
  have e2 := imul_nn (8070084681/2000000000) (65757192811/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-30160052477/10000000000) (-14363443167/5000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (9563865399/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (37091774789/10000000000) := iadd (9563865399/10000000000) (37091774789/10000000000) (iadd (9930979469/2500000000) (65818661123/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-283980799/1250000000) (5788853979/2500000000) hT hS19 (by norm_num)
  have f2 := imul_py (-889581189/5000000000) (-523698801/5000000000) hM hI19 (by norm_num)
  have f3 := icmul (897949633/10000000000) (459573729/2000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-704463487/2000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (24036628661/10000000000) := isub (-704463487/2000000000) (24036628661/10000000000) (isub (-122444879/1000000000) (12467289147/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (108670787/2000000000) (297632097/5000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (163577199/2500000000) (419054543/2500000000) hT hi19 (by norm_num)
  have hY := iadd (1197662731/10000000000) (1135741183/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-22000747573/10000000000) (-20932415067/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-45352671/10000000000) (-4246061/2500000000) hM hi19 (by norm_num)
  have hYI := isub (-21983763329/10000000000) (-5221765599/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-123/512) (-115/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-3846720891/20000000) (-1919010629653/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (17305908203/5000000000) (38980865479/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (145071579557/5000000000) (305308694571/10000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (163577199/10000000000) (471436361/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (290306736313/10000000000) (76445032733/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1237542051/2000000000) (-2616551883/5000000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-23261208741/10000000000) (-9069341529/10000000000) hw hi19 (by norm_num)
  have hZI := isub (1440815637/5000000000) (721124199/400000000) g3 g4 (by norm_num)
  have hPR2 : (15522239/16000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (756681687/200000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (433365781/625000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (17553790481/5000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15522239/16000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (433365781/625000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (5/8) (41/64) (28385/2048) (1331893/8388608) (15522239/16000000) (433365781/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

end RB2_G4x_c55
end EM

#print axioms EM.RB2_G4x_c55.tile0
#print axioms EM.RB2_G4x_c55.tile1
#print axioms EM.RB2_G4x_c55.tile2
#print axioms EM.RB2_G4x_c55.tile3
#print axioms EM.RB2_G4x_c55.tile4
#print axioms EM.RB2_G4x_c55.tile5
