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
namespace RB2_G4x_c58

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

theorem pt0 : ((-124113761/125000000) ≤ Real.cos (3339/1024) ∧ Real.cos (3339/1024) ≤ (-9929100879/10000000000)) ∧ ((-1188678141/10000000000) ≤ Real.sin (3339/1024) ∧ Real.sin (3339/1024) ≤ (-59433907/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (23/32) 23 32 (10194231/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 22 32 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-835889081/1000000000) ≤ Real.cos (1311/512) ∧ Real.cos (1311/512) ≤ (-8358890809/10000000000)) ∧ ((1372245979/2500000000) ≤ Real.sin (1311/512) ∧ Real.sin (1311/512) ≤ (5488983917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (23/32) 23 32 (3808543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 22 32 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9717450913/10000000000) ≤ Real.cos (61/256) ∧ Real.cos (61/256) ≤ (4858725457/5000000000)) ∧ ((236032789/1000000000) ≤ Real.sin (61/256) ∧ Real.sin (61/256) ≤ (2360327891/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (23/32) 23 32 (6194255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 22 32 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-394271573/400000000) ≤ Real.cos (6781/2048) ∧ Real.cos (6781/2048) ≤ (-2464197331/2500000000)) ∧ ((-84316431/500000000) ≤ Real.sin (6781/2048) ∧ Real.sin (6781/2048) ≤ (-1686328619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (23/32) 23 32 (5276367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 22 32 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((279752829/312500000) ≤ Real.cos (5961/1024) ∧ Real.cos (5961/1024) ≤ (8952090529/10000000000)) ∧ ((-2228232213/5000000000) ≤ Real.sin (5961/1024) ∧ Real.sin (5961/1024) ≤ (-178258577/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (23/32) 23 32 (4628321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 22 32 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-89727367/1000000000) ≤ Real.cos (3401/2048) ∧ Real.cos (3401/2048) ≤ (-897273669/10000000000)) ∧ ((9959663647/10000000000) ≤ Real.sin (3401/2048) ∧ Real.sin (3401/2048) ≤ (311239489/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (23/32) 23 32 (4142909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 22 32 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-374719521/400000000) ≤ Real.cos (3583/1024) ∧ Real.cos (3583/1024) ≤ (-1170998503/1250000000)) ∧ ((-3498685521/10000000000) ≤ Real.sin (3583/1024) ∧ Real.sin (3583/1024) ≤ (-43733569/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (23/32) 23 32 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 22 32 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((496776389/1250000000) ≤ Real.cos (1311/256) ∧ Real.cos (1311/256) ≤ (3974211113/10000000000)) ∧ ((-9176363443/10000000000) ≤ Real.sin (1311/256) ∧ Real.sin (1311/256) ≤ (-4588181721/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (23/32) 23 32 (3458261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 22 32 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9586506067/10000000000) ≤ Real.cos (591/2048) ∧ Real.cos (591/2048) ≤ (2396626517/2500000000)) ∧ ((2845856887/10000000000) ≤ Real.sin (591/2048) ∧ Real.sin (591/2048) ≤ (355732111/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (23/32) 23 32 (3206045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (1722623/8388608) :=
  rpow_hi 10 (by norm_num) (11/16) 22 32 (1722623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-5957041/200000000) ≤ Real.cos (1639/1024) ∧ Real.cos (1639/1024) ≤ (-297852049/10000000000)) ∧ ((9995563223/10000000000) ≤ Real.sin (1639/1024) ∧ Real.sin (1639/1024) ≤ (1249445403/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (23/32) 23 32 (2993771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3226731/16777216) :=
  rpow_hi 11 (by norm_num) (11/16) 22 32 (3226731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-294321603/312500000) ≤ Real.cos (1433/512) ∧ Real.cos (1433/512) ≤ (-1883658259/2000000000)) ∧ ((1680460433/5000000000) ≤ Real.sin (1433/512) ∧ Real.sin (1433/512) ≤ (3360920867/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (23/32) 23 32 (703069/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3039367/16777216) :=
  rpow_hi 12 (by norm_num) (11/16) 22 32 (3039367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-362663771/500000000) ≤ Real.cos (7989/2048) ∧ Real.cos (7989/2048) ≤ (-7253275419/10000000000)) ∧ ((-6884039199/10000000000) ≤ Real.sin (7989/2048) ∧ Real.sin (7989/2048) ≤ (-3442019599/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1327525/8388608) ≤ (((13:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (23/32) 23 32 (1327525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2876631/16777216) :=
  rpow_hi 13 (by norm_num) (11/16) 22 32 (2876631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((518698881/2500000000) ≤ Real.cos (10079/2048) ∧ Real.cos (10079/2048) ≤ (82991821/400000000)) ∧ ((-9782393549/10000000000) ≤ Real.sin (10079/2048) ∧ Real.sin (10079/2048) ≤ (-2445598387/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2517329/16777216) ≤ (((14:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (23/32) 23 32 (2517329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (683435/4194304) :=
  rpow_hi 14 (by norm_num) (11/16) 22 32 (683435/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-2475489161/2500000000) ≤ Real.cos (6721/2048) ∧ Real.cos (6721/2048) ≤ (-9901956643/10000000000)) ∧ ((-1396873161/10000000000) ≤ Real.sin (6721/2048) ∧ Real.sin (6721/2048) ≤ (-34921829/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (45/64) 45 64 (10305239/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 44 64 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-2134125387/2500000000) ≤ Real.cos (83/32) ∧ Real.cos (83/32) ≤ (-8536501547/10000000000)) ∧ ((5208468233/10000000000) ≤ Real.sin (83/32) ∧ Real.sin (83/32) ≤ (2604234117/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (45/64) 45 64 (968621/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 44 64 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((9609798363/10000000000) ≤ Real.cos (287/1024) ∧ Real.cos (287/1024) ≤ (2402449591/2500000000)) ∧ ((691546067/2500000000) ≤ Real.sin (287/1024) ∧ Real.sin (287/1024) ≤ (2766184269/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (45/64) 45 64 (1582473/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 44 64 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-976379007/1000000000) ≤ Real.cos (215/64) ∧ Real.cos (215/64) ≤ (-9763790069/10000000000)) ∧ ((-1080324429/5000000000) ≤ Real.sin (215/64) ∧ Real.sin (215/64) ≤ (-2160648857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (45/64) 45 64 (5410737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 44 64 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((1147545471/1250000000) ≤ Real.cos (12033/2048) ∧ Real.cos (12033/2048) ≤ (9180363769/10000000000)) ∧ ((-1982480837/5000000000) ≤ Real.sin (12033/2048) ∧ Real.sin (12033/2048) ≤ (-3964961673/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (45/64) 45 64 (4759727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 44 64 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-185475369/1250000000) ≤ Real.cos (1761/1024) ∧ Real.cos (1761/1024) ≤ (-1483802951/10000000000)) ∧ ((9889303757/10000000000) ≤ Real.sin (1761/1024) ∧ Real.sin (1761/1024) ≤ (4944651879/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (45/64) 45 64 (533851/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 44 64 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-456458991/500000000) ≤ Real.cos (7295/2048) ∧ Real.cos (7295/2048) ≤ (-9129179819/10000000000)) ∧ ((-4081430611/10000000000) ≤ Real.sin (7295/2048) ∧ Real.sin (7295/2048) ≤ (-408143061/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (45/64) 45 64 (1944037/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 44 64 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((1143592933/2500000000) ≤ Real.cos (83/16) ∧ Real.cos (83/16) ≤ (4574371733/10000000000)) ∧ ((-8892419427/10000000000) ≤ Real.sin (83/16) ∧ Real.sin (83/16) ≤ (-4446209713/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (45/64) 45 64 (3579051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 44 64 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((9364598123/10000000000) ≤ Real.cos (367/1024) ∧ Real.cos (367/1024) ≤ (2341149531/2500000000)) ∧ ((219234303/625000000) ≤ Real.sin (367/1024) ∧ Real.sin (367/1024) ≤ (3507748849/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (45/64) 45 64 (3323491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((10:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (1722623/8388608) :=
  rpow_hi 10 (by norm_num) (11/16) 44 64 (1722623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-102363901/1000000000) ≤ Real.cos (3427/2048) ∧ Real.cos (3427/2048) ≤ (-1023639009/10000000000)) ∧ ((9947470189/10000000000) ≤ Real.sin (3427/2048) ∧ Real.sin (3427/2048) ≤ (994747019/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (45/64) 45 64 (3108067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((11:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3226731/16777216) :=
  rpow_hi 11 (by norm_num) (11/16) 44 64 (3226731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-9644164149/10000000000) ≤ Real.cos (2943/1024) ∧ Real.cos (2943/1024) ≤ (-2411041037/2500000000)) ∧ ((2643879321/10000000000) ≤ Real.sin (2943/1024) ∧ Real.sin (2943/1024) ≤ (1321939661/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (45/64) 45 64 (2923615/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((12:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3039367/16777216) :=
  rpow_hi 12 (by norm_num) (11/16) 44 64 (3039367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (23/32) 46 64 (10194231/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((2:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (2576311/4194304) :=
  rpow_hi 2 (by norm_num) (45/64) 45 64 (2576311/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (23/32) 46 64 (3808543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((3:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (7748973/16777216) :=
  rpow_hi 3 (by norm_num) (45/64) 45 64 (7748973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (23/32) 46 64 (6194255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((4:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (6329897/16777216) :=
  rpow_hi 4 (by norm_num) (45/64) 45 64 (6329897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (23/32) 46 64 (5276367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((5:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (2705371/8388608) :=
  rpow_hi 5 (by norm_num) (45/64) 45 64 (2705371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (23/32) 46 64 (4628321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((6:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (1189933/4194304) :=
  rpow_hi 6 (by norm_num) (45/64) 45 64 (1189933/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (23/32) 46 64 (4142909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((7:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (4270813/16777216) :=
  rpow_hi 7 (by norm_num) (45/64) 45 64 (4270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (23/32) 46 64 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((8:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (3888079/16777216) :=
  rpow_hi 8 (by norm_num) (45/64) 45 64 (3888079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (23/32) 46 64 (3458261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((9:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (223691/1048576) :=
  rpow_hi 9 (by norm_num) (45/64) 45 64 (223691/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (23/32) 46 64 (3206045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((10:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (415437/2097152) :=
  rpow_hi 10 (by norm_num) (45/64) 45 64 (415437/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (23/32) 46 64 (2993771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((11:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (388509/2097152) :=
  rpow_hi 11 (by norm_num) (45/64) 45 64 (388509/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 24 32 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((2:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2548559/4194304) :=
  rpow_hi 2 (by norm_num) (23/32) 23 32 (2548559/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 24 32 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((3:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (7617091/16777216) :=
  rpow_hi 3 (by norm_num) (23/32) 23 32 (7617091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 24 32 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((4:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1548565/4194304) :=
  rpow_hi 4 (by norm_num) (23/32) 23 32 (1548565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 24 32 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((5:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1319093/4194304) :=
  rpow_hi 5 (by norm_num) (23/32) 23 32 (1319093/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 24 32 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((6:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2314163/8388608) :=
  rpow_hi 6 (by norm_num) (23/32) 23 32 (2314163/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 24 32 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((7:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2071457/8388608) :=
  rpow_hi 7 (by norm_num) (23/32) 23 32 (2071457/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 24 32 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((8:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 8 (by norm_num) (23/32) 23 32 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 24 32 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((9:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1729133/8388608) :=
  rpow_hi 9 (by norm_num) (23/32) 23 32 (1729133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 24 32 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((10:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1603025/8388608) :=
  rpow_hi 10 (by norm_num) (23/32) 23 32 (1603025/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 11 (by norm_num) (3/4) 24 32 (1388817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((11:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (187111/1048576) :=
  rpow_hi 11 (by norm_num) (23/32) 23 32 (187111/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 12 (by norm_num) (3/4) 24 32 (2602157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((12:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2812281/16777216) :=
  rpow_hi 12 (by norm_num) (23/32) 23 32 (2812281/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-987044743/1000000000) ≤ Real.cos (1691/512) ∧ Real.cos (1691/512) ≤ (-9870447429/10000000000)) ∧ ((-1604452411/10000000000) ≤ Real.sin (1691/512) ∧ Real.sin (1691/512) ≤ (-160445241/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-1740940421/2000000000) ≤ Real.cos (1345/512) ∧ Real.cos (1345/512) ≤ (-1088087763/1250000000)) ∧ ((4922211013/10000000000) ≤ Real.sin (1345/512) ∧ Real.sin (1345/512) ≤ (2461105507/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((379408117/400000000) ≤ Real.cos (165/512) ∧ Real.cos (165/512) ≤ (4742601463/5000000000)) ∧ ((3167163629/10000000000) ≤ Real.sin (165/512) ∧ Real.sin (165/512) ≤ (316716363/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-4823347261/5000000000) ≤ Real.cos (1745/512) ∧ Real.cos (1745/512) ≤ (-9646694521/10000000000)) ∧ ((-1317315909/5000000000) ≤ Real.sin (1745/512) ∧ Real.sin (1745/512) ≤ (-2634631817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((1172709473/1250000000) ≤ Real.cos (759/128) ∧ Real.cos (759/128) ≤ (1876335157/2000000000)) ∧ ((-1730907239/5000000000) ≤ Real.sin (759/128) ∧ Real.sin (759/128) ≤ (-3461814477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((-16096691/78125000) ≤ Real.cos (1821/1024) ∧ Real.cos (1821/1024) ≤ (-2060376447/10000000000)) ∧ ((9785440659/10000000000) ≤ Real.sin (1821/1024) ∧ Real.sin (1821/1024) ≤ (489272033/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((-8854163353/10000000000) ≤ Real.cos (29/8) ∧ Real.cos (29/8) ≤ (-1106770419/1250000000)) ∧ ((-4647987881/10000000000) ≤ Real.sin (29/8) ∧ Real.sin (29/8) ≤ (-116199697/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((2577183873/5000000000) ≤ Real.cos (1345/256) ∧ Real.cos (1345/256) ≤ (5154367747/10000000000)) ∧ ((-1713855223/2000000000) ≤ Real.sin (1345/256) ∧ Real.sin (1345/256) ≤ (-4284638057/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((1137384861/1250000000) ≤ Real.cos (219/512) ∧ Real.cos (219/512) ≤ (9099078889/10000000000)) ∧ ((4148103587/10000000000) ≤ Real.sin (219/512) ∧ Real.sin (219/512) ≤ (1037025897/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((-348802021/2000000000) ≤ Real.cos (447/256) ∧ Real.cos (447/256) ≤ (-218001263/1250000000)) ∧ ((1969349423/2000000000) ≤ Real.sin (447/256) ∧ Real.sin (447/256) ≤ (2461686779/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-4907765679/5000000000) ≤ Real.cos (755/256) ∧ Real.cos (755/256) ≤ (-9815531357/10000000000)) ∧ ((23898693/125000000) ≤ Real.sin (755/256) ∧ Real.sin (755/256) ≤ (1911895441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((-1220278979/2000000000) ≤ Real.cos (8307/2048) ∧ Real.cos (8307/2048) ≤ (-3050697447/5000000000)) ∧ ((-7922940133/10000000000) ≤ Real.sin (8307/2048) ∧ Real.sin (8307/2048) ≤ (-1980735033/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp126 : (1381809/8388608) ≤ (((13:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (45/64) 45 64 (1381809/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((13:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2876631/16777216) :=
  rpow_hi 13 (by norm_num) (11/16) 44 64 (2876631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt128 : ((1801855563/5000000000) ≤ Real.cos (5203/1024) ∧ Real.cos (5203/1024) ≤ (3603711127/10000000000)) ∧ ((-1865618033/2000000000) ≤ Real.sin (5203/1024) ∧ Real.sin (5203/1024) ≤ (-2332022541/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp129 : (2623301/16777216) ≤ (((14:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (45/64) 45 64 (2623301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((14:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (683435/4194304) :=
  rpow_hi 14 (by norm_num) (11/16) 44 64 (683435/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (3521/256) ≤ t) (h4 : t ≤ (14115/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3521/256) ≤ t ∧ t ≤ (14115/1024) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1220285611374144147/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (978377245361617191/102400000000000000) := imul_nn (1220285611374144147/128000000000000000) (978377245361617191/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (852021/262144) (857547/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3339/1024) (2763/262144) (by norm_num) hx2
  have hc2r : (-4970814779/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-247900517/250000000) := cos_encl2 _ (3339/1024) (isub (-4970814779/5000000000) (-247900517/250000000) (imul_py (-124113761/125000000) (-4964274679/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-6264339/5000000000) (6264339/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-25866619/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-135494913/1250000000) := sin_encl2 _ (3339/1024) (iadd (-25866619/200000000) (-135494913/1250000000) (imul_py (-1188678141/10000000000) (-1188612113/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-104652809/10000000000) (104652809/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4970814779/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-247900517/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-25866619/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-135494913/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-19290771/31250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1205041473/2000000000) := imul_px (-19290771/31250000) (-1205041473/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-32122671/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-131727833/2000000000) := imul_px (-32122671/400000000) (-131727833/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (11959229/31250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (794958527/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-32122671/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-131727833/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1934106934198566869/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3101382490912584177/204800000000000000) := imul_nn (1934106934198566869/128000000000000000) (3101382490912584177/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2667407/1048576) (2702449/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1311/512) (17521/1048576) (by norm_num) hx3
  have hc3r : (-8450608041/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826600667/1000000000) := cos_encl2 _ (1311/512) (isub (-8450608041/10000000000) (-826600667/1000000000) (imul_py (-835889081/1000000000) (-8357723901/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-91717231/10000000000) (91717231/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5348546203/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5628655363/10000000000) := sin_encl2 _ (1311/512) (iadd (5348546203/10000000000) (5628655363/10000000000) (imul_nn (5488217649/10000000000) (5488983917/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-69835723/5000000000) (69835723/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8450608041/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-826600667/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5348546203/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5628655363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-794140313/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-750576063/2000000000) := imul_px (-794140313/2000000000) (-750576063/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2428313279/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (330593233/1250000000) := imul_nn (2428313279/10000000000) (330593233/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-28749657/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (173369/7812500) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (203155813/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1986106699/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2440571222749925559/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (195675449072198097/10240000000000000) := imul_nn (2440571222749925559/128000000000000000) (195675449072198097/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (227733/1048576) (271979/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (61/256) (22123/1048576) (by norm_num) hx4
  have hc4r : (483274481/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1953449887/2000000000) := cos_encl2 _ (61/256) (isub (483274481/500000000) (1953449887/2000000000) (imul_nn (9715288141/10000000000) (4858725457/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-49798521/10000000000) (49798521/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2154782451/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2565348001/10000000000) := sin_encl2 _ (61/256) (iadd (2154782451/10000000000) (2565348001/10000000000) (imul_nn (2359802561/10000000000) (2360327891/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-20502011/1000000000) (20502011/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (483274481/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1953449887/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2154782451/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2565348001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1784280163/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3765791181/10000000000) := imul_nn (1784280163/5000000000) (3765791181/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (198889851/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (989077319/10000000000) := imul_nn (198889851/2500000000) (989077319/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3424812041/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3987703501/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (605201477/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1487592009/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5666830889677181007/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (454344322680397677/20480000000000000) := imul_nn (5666830889677181007/256000000000000000) (454344322680397677/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3446145/1048576) (3497599/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6781/2048) (25727/1048576) (by norm_num) hx5
  have hc5r : (-98981637/100000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4906224089/5000000000) := cos_encl2 _ (6781/2048) (isub (-98981637/100000000) (-4906224089/5000000000) (imul_py (-394271573/400000000) (-9853822553/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-66199/16000000) (66199/16000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-241020839/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1443982963/10000000000) := sin_encl2 _ (6781/2048) (iadd (-241020839/1250000000) (-1443982963/10000000000) (imul_py (-84316431/500000000) (-337164211/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-60459523/2500000000) (60459523/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-98981637/100000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4906224089/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-241020839/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1443982963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3273504843/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3085975513/10000000000) := imul_px (-3273504843/10000000000) (-3085975513/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-637680207/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-227063419/5000000000) := imul_px (-637680207/10000000000) (-227063419/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (75653599/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (225431997/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1783125701/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (126052859/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (6308785091148693041/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1011627396326662347/40960000000000000) := imul_nn (6308785091148693041/256000000000000000) (1011627396326662347/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6075589/1048576) (6132539/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5961/1024) (28475/1048576) (by norm_num) hx6
  have hc6r : (2206942627/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4536554863/5000000000) := cos_encl2 _ (5961/1024) (isub (2206942627/2500000000) (4536554863/5000000000) (imul_nn (1789757941/2000000000) (8952090529/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-121019197/10000000000) (121019197/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-293722893/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4211719371/10000000000) := sin_encl2 _ (5961/1024) (iadd (-293722893/625000000) (-4211719371/10000000000) (imul_py (-2228232213/5000000000) (-4454821233/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-121550931/5000000000) (121550931/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2206942627/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4536554863/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-293722893/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4211719371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (243531201/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1323571581/5000000000) := imul_nn (243531201/1000000000) (1323571581/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-171391413/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-580942309/5000000000) := imul_px (-171391413/1250000000) (-580942309/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (323327401/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (70977423/200000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (411994397/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (679586281/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (6851549634820468459/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1373326087696415973/51200000000000000) := imul_nn (6851549634820468459/256000000000000000) (1373326087696415973/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1710355/1048576) (1772269/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3401/2048) (30957/1048576) (by norm_num) hx7
  have hc7r : (-1191311783/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-602844523/10000000000) := cos_encl2 _ (3401/2048) (isub (-1191311783/10000000000) (-602844523/10000000000) (imul_py (-89727367/1000000000) (-224220659/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-294038113/10000000000) (294038113/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (99288331/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4993076883/5000000000) := sin_encl2 _ (3401/2048) (iadd (99288331/100000000) (4993076883/5000000000) (imul_nn (4977661609/5000000000) (311239489/312500000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-13245059/5000000000) (13245059/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1191311783/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-602844523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (99288331/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4993076883/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-312622901/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-37216097/2500000000) := imul_px (-312622901/10000000000) (-37216097/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2451792479/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (524111387/2000000000) := imul_nn (2451792479/10000000000) (524111387/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (2273996307/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1700003381/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (715946719/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3979729497/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (7321713668251410421/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5870263472164692321/204800000000000000) := imul_nn (7321713668251410421/256000000000000000) (5870263472164692321/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1817909/524288) (1851083/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3583/1024) (16587/524288) (by norm_num) hx8
  have hc8r : (-947867661/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9252611173/10000000000) := cos_encl2 _ (3583/1024) (isub (-947867661/1000000000) (-9252611173/10000000000) (imul_py (-374719521/400000000) (-4681649879/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-22137717/2000000000) (22137717/2000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-759012471/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-800139437/2500000000) := sin_encl2 _ (3583/1024) (iadd (-759012471/2000000000) (-800139437/2500000000) (imul_py (-3498685521/10000000000) (-1748467291/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-148188417/5000000000) (148188417/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-947867661/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9252611173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-759012471/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-800139437/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2269204497/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2075716651/10000000000) := imul_px (-2269204497/10000000000) (-2075716651/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-454270829/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-359004117/5000000000) := imul_px (-454270829/5000000000) (-359004117/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (479181/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1324290111/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (977622609/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3261721263/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1934106934199383741/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6202764981822664353/204800000000000000) := imul_nn (1934106934199383741/64000000000000000) (6202764981822664353/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5334815/1048576) (5404897/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1311/256) (35041/1048576) (by norm_num) hx9
  have hc9r : (3665339049/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (428086409/1000000000) := cos_encl2 _ (1311/256) (isub (3665339049/10000000000) (428086409/1000000000) (imul_nn (1985996013/5000000000) (3974211113/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-306652977/10000000000) (306652977/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1861834489/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9038430621/10000000000) := sin_encl2 _ (1311/256) (iadd (-1861834489/2000000000) (-9038430621/10000000000) (imul_py (-9176363443/10000000000) (-9171239623/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-66404501/5000000000) (66404501/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3665339049/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (428086409/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1861834489/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9038430621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (755530541/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (945126687/10000000000) := imul_nn (755530541/10000000000) (945126687/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-513818421/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1863077409/10000000000) := imul_px (-513818421/2500000000) (-1863077409/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (760322351/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1134708399/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-50014233/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (699321927/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (810740211242874031/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3250098858762354987/102400000000000000) := imul_nn (810740211242874031/25600000000000000) (3250098858762354987/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (33241/131072) (42407/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (591/2048) (4583/131072) (by norm_num) hx10
  have hc10r : (9481139043/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9686012921/10000000000) := cos_encl2 _ (591/2048) (isub (9481139043/10000000000) (9686012921/10000000000) (imul_nn (1197580737/1250000000) (2396626517/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-99506853/10000000000) (99506853/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (627230027/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (795263503/2500000000) := sin_encl2 _ (591/2048) (iadd (627230027/2500000000) (795263503/2500000000) (imul_nn (177757327/625000000) (355732111/1250000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-83799281/2500000000) (83799281/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9481139043/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9686012921/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (627230027/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (795263503/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1811799909/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1989048557/10000000000) := imul_nn (1811799909/10000000000) (1989048557/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (239721261/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (163309479/2500000000) := imul_nn (239721261/5000000000) (163309479/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (128606113/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (851693071/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (47426757/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (205188177/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (4221494627759882557/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6769258355112319449/204800000000000000) := imul_nn (4221494627759882557/128000000000000000) (6769258355112319449/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (102503/65536) (107289/65536) hx11r (by norm_num)
  have hd11 := dtrig _ (1639/1024) (2393/65536) (by norm_num) hx11
  have hc11r : (-662832867/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6732733/1000000000) := cos_encl2 _ (1639/1024) (isub (-662832867/10000000000) (6732733/1000000000) (imul_py (-5957041/200000000) (-297653487/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-364980817/10000000000) (364980817/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4989011931/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5003219539/5000000000) := sin_encl2 _ (1639/1024) (iadd (4989011931/5000000000) (5003219539/5000000000) (imul_nn (2497224929/2500000000) (1249445403/1250000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-5437927/5000000000) (5437927/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-662832867/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (6732733/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4989011931/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5003219539/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-127481423/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (6474471/5000000000) := imul_px (-127481423/10000000000) (6474471/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1780505089/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1924519967/10000000000) := imul_nn (1780505089/10000000000) (1924519967/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2444640837/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4271414297/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (431983829/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3976401737/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (8749356313900248823/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7014891472354044939/204800000000000000) := imul_nn (8749356313900248823/256000000000000000) (7014891472354044939/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2895303/1048576) (2974265/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1433/512) (39481/1048576) (by norm_num) hx12
  have hc12r : (-4772418371/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4642534907/5000000000) := cos_encl2 _ (1433/512) (isub (-4772418371/5000000000) (-4642534907/5000000000) (imul_py (-294321603/312500000) (-470580763/500000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-63272723/5000000000) (63272723/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (750980217/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3715538519/10000000000) := sin_encl2 _ (1433/512) (iadd (750980217/2500000000) (3715538519/10000000000) (imul_nn (83963463/250000000) (3360920867/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-88654413/2500000000) (88654413/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4772418371/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4642534907/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (750980217/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3715538519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1729146351/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1556407153/10000000000) := imul_px (-1729146351/10000000000) (-1556407153/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (50353137/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (673108409/10000000000) := imul_nn (50353137/1000000000) (673108409/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (357747243/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (339375893/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (532690103/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2324755073/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1327525/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2876631/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (9031186687618769079/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (724085203611643989/20480000000000000) := imul_nn (9031186687618769079/256000000000000000) (724085203611643989/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4049553/1048576) (4131183/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (7989/2048) (40815/1048576) (by norm_num) hx13
  have hc13r : (-3760615629/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6979824881/10000000000) := cos_encl2 _ (7989/2048) (isub (-3760615629/5000000000) (-6979824881/10000000000) (imul_py (-362663771/500000000) (-7247780719/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-133977919/5000000000) (133977919/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1791591817/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6596496143/10000000000) := sin_encl2 _ (7989/2048) (iadd (-1791591817/2500000000) (-6596496143/10000000000) (imul_py (-6884039199/10000000000) (-1719706053/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-282328069/10000000000) (282328069/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3760615629/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6979824881/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1791591817/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6596496143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1289594591/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-220916081/2000000000) := imul_px (-1289594591/10000000000) (-220916081/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1228749409/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-521958681/5000000000) := imul_px (-1228749409/10000000000) (-521958681/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-114820021/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1610426739/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (717350553/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (225349549/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2517329/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (683435/4194304) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (116151510719650259/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (931257355188299637/25600000000000000) := imul_nn (116151510719650259/3200000000000000) (931257355188299637/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (639817/131072) (650295/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10079/2048) (5239/131072) (by norm_num) hx14
  have hc14r : (1682131979/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2465801689/10000000000) := cos_encl2 _ (10079/2048) (isub (1682131979/10000000000) (2465801689/10000000000) (imul_nn (2073138143/10000000000) (82991821/400000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-97751541/2500000000) (97751541/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-616582747/625000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9691648809/10000000000) := sin_encl2 _ (10079/2048) (iadd (-616582747/625000000) (-9691648809/10000000000) (imul_py (-9782393549/10000000000) (-2443644803/2500000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-82930403/10000000000) (82930403/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1682131979/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2465801689/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-616582747/625000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9691648809/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (252394653/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (401786609/10000000000) := imul_nn (252394653/10000000000) (401786609/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-200936427/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1454178607/10000000000) := imul_px (-200936427/1250000000) (-1454178607/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-80426363/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (503053337/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-17279031/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (2151414177/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-19650521/312500000) (50266477/5000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-1190886341/5000000000) (29655479599/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (1766762571/5000000000) (2812506263/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (130733947/2500000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (35381025079/10000000000) := iadd (130733947/2500000000) (35381025079/10000000000) (iadd (-1505294677/5000000000) (29756012553/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4434445757/10000000000) (27736710359/10000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-672316931/10000000000) (13499243/2500000000) hM hI14 (by norm_num)
  have f3 := icmul (-1406554989/625000000) (-10179250249/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (15870057769/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (25456953557/5000000000) := isub (15870057769/10000000000) (25456953557/5000000000) (isub (-4488442729/10000000000) (2840902729/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-31389579/2500000000) (-17746499/2500000000) hM hr14 (by norm_num)
  have u2 := imul_px (-886318021/400000000) (-20000636231/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-22283508841/10000000000) (-20071622227/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (694282479/2000000000) (1107659763/2000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (408987733/10000000000) (125585267/2500000000) hM hi14 (by norm_num)
  have hYI := isub (2969071327/10000000000) (2564655541/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-115/512) (-99/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1902282190323/10000000000) (-1893632965087/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (51577148437/10000000000) (60305786133/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-38215575531/5000000000) (-47794283513/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-1938820671/2000000000) (-3750119293/5000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-86125254417/10000000000) (-55294522099/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (20340307/156250000) (605751433/2500000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (275368054733/10000000000) (38223778647/1250000000) hw hi14 (by norm_num)
  have hZI := isub (-38061056191/1250000000) (-272945049001/10000000000) g3 g4 (by norm_num)
  have hPR2 : (10046096577/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (72177571/15625000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (574648549/500000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (47804698541/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10046096577/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (574648549/500000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (11/16) (23/32) (14115/1024) (683435/4194304) (10046096577/10000000000) (574648549/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (45/64)) (h3 : (14115/1024) ≤ t) (h4 : t ≤ (7073/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14115/1024) ≤ t ∧ t ≤ (7073/512) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-19/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (978377245359048261/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2451315004053389441/256000000000000000) := imul_nn (978377245359048261/102400000000000000) (2451315004053389441/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3430113/1048576) (3452191/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6721/2048) (11039/1048576) (by norm_num) hx2
  have hc2r : (-9916662381/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4943351093/5000000000) := cos_encl2 _ (6721/2048) (isub (-9916662381/10000000000) (-4943351093/5000000000) (imul_py (-2475489161/2500000000) (-9901407923/10000000000) pt39.1 hd2.1 (by norm_num)) (imul_nx (-14705737/10000000000) (14705737/10000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1501117107/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-258510361/2000000000) := sin_encl2 _ (6721/2048) (iadd (-1501117107/10000000000) (-258510361/2000000000) (imul_py (-1396873161/10000000000) (-1396795751/10000000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-52121973/5000000000) (52121973/5000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9916662381/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4943351093/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1501117107/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-258510361/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-49260351/80000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6072809037/10000000000) := imul_px (-49260351/80000000) (-6072809037/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-466043619/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-396968581/5000000000) := imul_px (-466043619/5000000000) (-396968581/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (30739649/80000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3927190963/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-466043619/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-396968581/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (1550691245453721747/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7770484717755829927/512000000000000000) := imul_nn (1550691245453721747/102400000000000000) (7770484717755829927/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1351141/524288) (1368603/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (83/32) (8731/524288) (by norm_num) hx3
  have hc3r : (-8623238487/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8448580917/10000000000) := cos_encl2 _ (83/32) (isub (-8623238487/10000000000) (-8448580917/10000000000) (imul_py (-2134125387/2500000000) (-266728683/312500000) pt42.1 hd3.1 (by norm_num)) (imul_px (-86736939/10000000000) (86736939/10000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2532793567/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1070125423/2000000000) := sin_encl2 _ (83/32) (iadd (2532793567/5000000000) (1070125423/2000000000) (imul_nn (1041549203/2000000000) (2604234117/5000000000) pt42.2 hd3.1 (by norm_num)) (imul_nx (-142158881/10000000000) (142158881/10000000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8623238487/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8448580917/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2532793567/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1070125423/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2025907863/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-97554599/250000000) := imul_px (-2025907863/5000000000) (-97554599/250000000) hp3 hc3 (by norm_num)
  have hi3 : (292458181/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1257054129/5000000000) := imul_nn (292458181/1250000000) (1257054129/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-209359601/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (25007003/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (140757821/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (215021387/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (1956754490719409217/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (490263000810363847/25600000000000000) := imul_nn (1956754490719409217/102400000000000000) (490263000810363847/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271791/1048576) (315985/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (287/1024) (22097/1048576) (by norm_num) hx4
  have hc4r : (9549371829/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (966809111/1000000000) := cos_encl2 _ (287/1024) (isub (9549371829/10000000000) (966809111/1000000000) (imul_nn (384306583/400000000) (2402449591/2500000000) pt45.1 hd4.1 (by norm_num)) (imul_px (-29146373/5000000000) (29146373/5000000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1281529747/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2968694831/10000000000) := sin_encl2 _ (287/1024) (iadd (1281529747/5000000000) (2968694831/10000000000) (imul_nn (345696257/1250000000) (2766184269/10000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-101255281/5000000000) (101255281/5000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9549371829/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (966809111/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1281529747/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2968694831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (450361463/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1863780201/5000000000) := imul_nn (450361463/1250000000) (1863780201/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (967019187/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (286147213/2500000000) := imul_nn (967019187/10000000000) (286147213/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3393532103/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (750513481/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2374597397/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (716189987/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (4543443226798830441/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1138355435465268427/51200000000000000) := imul_nn (4543443226798830441/204800000000000000) (1138355435465268427/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (874197/262144) (887083/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (215/64) (6443/262144) (by norm_num) hx5
  have hc5r : (-4908447351/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-606733523/625000000) := cos_encl2 _ (215/64) (isub (-4908447351/5000000000) (-606733523/625000000) (imul_py (-976379007/1000000000) (-9760841/10000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-6638079/1250000000) (6638079/1250000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2400624213/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60000653/312500000) := sin_encl2 _ (215/64) (iadd (-2400624213/10000000000) (-60000653/312500000) (imul_py (-1080324429/5000000000) (-2159996251/10000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-47995071/2000000000) (47995071/2000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4908447351/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-606733523/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2400624213/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-60000653/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3246627691/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3130794069/10000000000) := imul_px (-3246627691/10000000000) (-3130794069/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-158786119/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-9675257/156250000) := imul_px (-158786119/2000000000) (-9675257/156250000) hp5 hs5 (by norm_num)
  have hS5 : (36726103/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (77721667/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (790333401/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4491087/20000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (5058136981628162583/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2534622945171265597/102400000000000000) := imul_nn (5058136981628162583/204800000000000000) (2534622945171265597/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (766555/131072) (773669/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12033/2048) (3557/131072) (by norm_num) hx6
  have hc6r : (1133672891/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9287963933/10000000000) := cos_encl2 _ (12033/2048) (isub (1133672891/1250000000) (9287963933/10000000000) (imul_nn (2294245823/2500000000) (9180363769/10000000000) pt51.1 hd6.1 (by norm_num)) (imul_nx (-26900041/2500000000) (26900041/2500000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-84281923/200000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3714367183/10000000000) := sin_encl2 _ (12033/2048) (iadd (-84281923/200000000) (-3714367183/10000000000) (imul_py (-1982480837/5000000000) (-3963501659/10000000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-62283619/2500000000) (62283619/2500000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1133672891/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9287963933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-84281923/200000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3714367183/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1286500327/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1354914189/5000000000) := imul_nn (1286500327/5000000000) (1354914189/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1229491999/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1053772793/10000000000) := imul_px (-1229491999/10000000000) (-1053772793/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1359952533/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1665800857/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (351174803/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1191770707/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (5493304350780511917/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3440855621068632723/128000000000000000) := imul_nn (5493304350780511917/204800000000000000) (3440855621068632723/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (886063/524288) (917201/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1761/1024) (15569/524288) (by norm_num) hx7
  have hc7r : (-11109193/62500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297370199/2500000000) := cos_encl2 _ (1761/1024) (isub (-11109193/62500000) (-297370199/2500000000) (imul_py (-185475369/1250000000) (-370787181/2500000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-36708491/1250000000) (36708491/1250000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (246022029/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1986673209/2000000000) := sin_encl2 _ (1761/1024) (iadd (246022029/250000000) (1986673209/2000000000) (imul_nn (9884943447/10000000000) (4944651879/5000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-44062287/10000000000) (44062287/10000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-11109193/62500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-297370199/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (246022029/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1986673209/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-466442211/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-302794223/10000000000) := imul_px (-466442211/10000000000) (-302794223/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1252547323/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2606704431/10000000000) := imul_nn (1252547323/5000000000) (2606704431/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (450692571/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3028807491/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2856269449/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1899237569/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp58 rp59 h1 h2
  have hx8r : (5870263472159537523/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14707890024307782071/512000000000000000) := imul_nn (5870263472159537523/204800000000000000) (14707890024307782071/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3701905/1048576) (3768175/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7295/2048) (33135/1048576) (by norm_num) hx8
  have hc8r : (-4629076511/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-44978243/50000000) := cos_encl2 _ (7295/2048) (isub (-4629076511/5000000000) (-44978243/50000000) (imul_py (-456458991/500000000) (-4562310901/5000000000) pt57.1 hd8.1 (by norm_num)) (imul_nx (-64486601/5000000000) (64486601/5000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-109247817/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-947727691/2500000000) := sin_encl2 _ (7295/2048) (iadd (-109247817/250000000) (-947727691/2500000000) (imul_py (-4081430611/10000000000) (-4079392833/10000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-288482069/10000000000) (288482069/10000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4629076511/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-44978243/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-109247817/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-947727691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2216410933/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2084717001/10000000000) := imul_px (-2216410933/10000000000) (-2084717001/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1046161391/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-439266609/5000000000) := imul_px (-1046161391/10000000000) (-439266609/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (18525961/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (94409049/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (905054029/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (18249637/62500000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp61 rp62 h1 h2
  have hx9r : (1550691245454376683/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15540969435505386103/512000000000000000) := imul_nn (1550691245454376683/51200000000000000) (15540969435505386103/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1351141/262144) (1368603/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (83/16) (8731/262144) (by norm_num) hx9
  have hc9r : (1068915639/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2435271869/5000000000) := cos_encl2 _ (83/16) (isub (1068915639/2500000000) (2435271869/5000000000) (imul_nn (4571834561/10000000000) (4574371733/10000000000) pt60.1 hd9.1 (by norm_num)) (imul_nx (-59234401/2000000000) (59234401/2000000000) pt60.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-904477401/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8530403/9765625) := sin_encl2 _ (83/16) (iadd (-904477401/1000000000) (-8530403/9765625) (imul_py (-8892419427/10000000000) (-1777497451/2000000000) pt60.2 hd9.1 (by norm_num)) (imul_px (-152354583/10000000000) (152354583/10000000000) pt60.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1068915639/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2435271869/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-904477401/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8530403/9765625) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (912118813/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1075315817/10000000000) := imul_nn (912118813/10000000000) (1075315817/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1996899951/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1863448937/10000000000) := imul_px (-1996899951/10000000000) (-1863448937/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (189834147/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2019406307/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-186791893/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1056492983/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (650019771751954953/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8143092181376598237/256000000000000000) := imul_nn (650019771751954953/20480000000000000) (8143092181376598237/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (169511/524288) (206297/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (367/1024) (18393/524288) (by norm_num) hx10
  have hc10r : (9235777077/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (948765649/1000000000) := cos_encl2 _ (367/1024) (isub (9235777077/10000000000) (948765649/1000000000) (imul_nn (9358835443/10000000000) (2341149531/2500000000) pt63.1 hd10.1 (by norm_num)) (imul_px (-61529183/5000000000) (61529183/5000000000) pt63.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (198566421/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1918138201/5000000000) := sin_encl2 _ (367/1024) (iadd (198566421/625000000) (1918138201/5000000000) (imul_nn (3505590289/10000000000) (3507748849/10000000000) pt63.2 hd10.1 (by norm_num)) (imul_px (-328527553/10000000000) (328527553/10000000000) pt63.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9235777077/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (948765649/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (198566421/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1918138201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (914782941/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (121769721/625000000) := imul_nn (914782941/5000000000) (121769721/625000000) hp10 hc10 (by norm_num)
  have hi10 : (78670229/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (787789579/10000000000) := imul_nn (78670229/1250000000) (787789579/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2778736617/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3967721843/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (442569939/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (922141281/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp67 rp68 h1 h2
  have hx11r : (3384629177553578091/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16960313264509187199/512000000000000000) := imul_nn (3384629177553578091/102400000000000000) (16960313264509187199/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (858253/524288) (896371/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3427/2048) (19059/524288) (by norm_num) hx11
  have hc11r : (-692625507/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-330675323/5000000000) := cos_encl2 _ (3427/2048) (isub (-692625507/5000000000) (-330675323/5000000000) (imul_py (-102363901/1000000000) (-20459253/200000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-90403001/2500000000) (90403001/2500000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9903686013/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9984681677/10000000000) := sin_encl2 _ (3427/2048) (iadd (9903686013/10000000000) (9984681677/10000000000) (imul_nn (3976359/4000000) (994747019/1000000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-37211487/10000000000) (37211487/10000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-692625507/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-330675323/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9903686013/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9984681677/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-66605693/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-24503733/2000000000) := imul_px (-66605693/2500000000) (-24503733/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (229338703/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (960167703/5000000000) := imul_nn (229338703/1250000000) (960167703/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (502462769/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1922601589/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2277279563/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (235288623/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp70 rp71 h1 h2
  have hx12r : (7014891472348878849/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17575744733956840189/512000000000000000) := imul_nn (7014891472348878849/204800000000000000) (17575744733956840189/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1487059/524288) (1526573/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (2943/1024) (19757/524288) (by norm_num) hx12
  have hc12r : (-9743794741/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9537685981/10000000000) := cos_encl2 _ (2943/1024) (isub (-9743794741/10000000000) (-9537685981/10000000000) (imul_py (-9644164149/10000000000) (-9637316573/10000000000) pt69.1 hd12.1 (by norm_num)) (imul_px (-194591/19531250) (194591/19531250) pt69.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (569644093/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (93978283/312500000) := sin_encl2 _ (2943/1024) (iadd (569644093/2500000000) (93978283/312500000) (imul_nn (1321001053/5000000000) (1321939661/5000000000) pt69.2 hd12.1 (by norm_num)) (imul_nx (-181712867/5000000000) (181712867/5000000000) pt69.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9743794741/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9537685981/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (569644093/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (93978283/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-88259483/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-207755877/1250000000) := imul_px (-88259483/500000000) (-207755877/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (397067073/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (272402279/5000000000) := imul_nn (397067073/10000000000) (272402279/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (149424837/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1091578081/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (668586659/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2154711263/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-682236301/10000000000) (-55450623/2500000000) hM hS12 (by norm_num)
  have e2 := imul_nn (36863674577/10000000000) (29766157741/5000000000) hT hI12 (by norm_num)
  have e3 := icmul (-264778449/125000000) (-623267631/312500000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (3749790589/2500000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (19682974399/5000000000) := iadd (3749790589/2500000000) (19682974399/5000000000) (iadd (9045359569/2500000000) (5931051299/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5149247007/5000000000) (6031821693/2000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-67334727/500000000) (-793946657/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (1191201219/2500000000) (817206837/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (182191439/400000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (26740998129/10000000000) := isub (182191439/400000000) (26740998129/10000000000) (isub (11092440671/10000000000) (6301160601/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (45/64) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (493420207/10000000000) (551621769/10000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (2736621941/5000000000) (7526177029/10000000000) hT hi12 (by norm_num)
  have hY := iadd (5966664089/10000000000) (4038899399/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4877025963/2000000000) (-22909954717/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-6810057/400000000) (-117879287/10000000000) hM hi12 (by norm_num)
  have hYI := isub (-758351579/312500000) (-5684925823/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-225/1024) (-209/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-955294208527/5000000000) (-1902077112197/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (12922668457/2500000000) (56121215821/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (79033539713/2500000000) (33725509183/1000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (410493291/2000000000) (1528754709/5000000000) hwi hi12 (by norm_num)
  have hZ := iadd (318186625307/10000000000) (10634768789/312500000) g1 g2 (by norm_num)
  have g3 := imul_px (-2476614747/2500000000) (-8591233019/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-1626401997/156250000) (-18881304789/2500000000) hw hi12 (by norm_num)
  have hZI := isub (8202345021/1250000000) (95498494789/10000000000) g3 g4 (by norm_num)
  have hPR2 : (13169892299/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (9686474677/2500000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3276064691/2000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (7907561477/2000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13169892299/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3276064691/2000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (11/16) (45/64) (7073/512) (3039367/16777216) (13169892299/10000000000) (3276064691/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (45/64) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (14115/1024) ≤ t) (h4 : t ≤ (7073/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14115/1024) ≤ t ∧ t ≤ (7073/512) := ⟨h3, h4⟩
  have hM : (-19/64) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2576311/4194304) := rpow_mid 2 (by norm_num) rp72 rp73 h1 h2
  have hx2r : (978377245359048261/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2451315004053389441/256000000000000000) := imul_nn (978377245359048261/102400000000000000) (2451315004053389441/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3430113/1048576) (3452191/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6721/2048) (11039/1048576) (by norm_num) hx2
  have hc2r : (-9916662381/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4943351093/5000000000) := cos_encl2 _ (6721/2048) (isub (-9916662381/10000000000) (-4943351093/5000000000) (imul_py (-2475489161/2500000000) (-9901407923/10000000000) pt39.1 hd2.1 (by norm_num)) (imul_nx (-14705737/10000000000) (14705737/10000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1501117107/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-258510361/2000000000) := sin_encl2 _ (6721/2048) (iadd (-1501117107/10000000000) (-258510361/2000000000) (imul_py (-1396873161/10000000000) (-1396795751/10000000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-52121973/5000000000) (52121973/5000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9916662381/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4943351093/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1501117107/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-258510361/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6091214747/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3003696379/5000000000) := imul_px (-6091214747/10000000000) (-3003696379/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-184409357/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-392692437/5000000000) := imul_px (-184409357/2000000000) (-392692437/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3908785253/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1996303621/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-184409357/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-392692437/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7748973/16777216) := rpow_mid 3 (by norm_num) rp74 rp75 h1 h2
  have hx3r : (1550691245453721747/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7770484717755829927/512000000000000000) := imul_nn (1550691245453721747/102400000000000000) (7770484717755829927/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1351141/524288) (1368603/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (83/32) (8731/524288) (by norm_num) hx3
  have hc3r : (-8623238487/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8448580917/10000000000) := cos_encl2 _ (83/32) (isub (-8623238487/10000000000) (-8448580917/10000000000) (imul_py (-2134125387/2500000000) (-266728683/312500000) pt42.1 hd3.1 (by norm_num)) (imul_px (-86736939/10000000000) (86736939/10000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2532793567/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1070125423/2000000000) := sin_encl2 _ (83/32) (iadd (2532793567/5000000000) (1070125423/2000000000) (imul_nn (1041549203/2000000000) (2604234117/5000000000) pt42.2 hd3.1 (by norm_num)) (imul_nx (-142158881/10000000000) (142158881/10000000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8623238487/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8448580917/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2532793567/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1070125423/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1991428203/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1917885763/5000000000) := imul_px (-1991428203/5000000000) (-1917885763/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2299845983/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1235659869/5000000000) := imul_nn (2299845983/10000000000) (1235659869/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-74071153/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (39208929/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (688899599/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (105370929/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6329897/16777216) := rpow_mid 4 (by norm_num) rp76 rp77 h1 h2
  have hx4r : (1956754490719409217/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (490263000810363847/25600000000000000) := imul_nn (1956754490719409217/102400000000000000) (490263000810363847/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271791/1048576) (315985/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (287/1024) (22097/1048576) (by norm_num) hx4
  have hc4r : (9549371829/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (966809111/1000000000) := cos_encl2 _ (287/1024) (isub (9549371829/10000000000) (966809111/1000000000) (imul_nn (384306583/400000000) (2402449591/2500000000) pt45.1 hd4.1 (by norm_num)) (imul_px (-29146373/5000000000) (29146373/5000000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1281529747/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2968694831/10000000000) := sin_encl2 _ (287/1024) (iadd (1281529747/5000000000) (2968694831/10000000000) (imul_nn (345696257/1250000000) (2766184269/10000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-101255281/5000000000) (101255281/5000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9549371829/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (966809111/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1281529747/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2968694831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1762844449/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1823843149/5000000000) := imul_nn (1762844449/5000000000) (1823843149/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (946297889/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (56003131/500000000) := imul_nn (946297889/10000000000) (56003131/500000000) hp4 hs4 (by norm_num)
  have hS4 : (690323549/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1902261007/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2324097087/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (701499371/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2705371/8388608) := rpow_mid 5 (by norm_num) rp78 rp79 h1 h2
  have hx5r : (4543443226798830441/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1138355435465268427/51200000000000000) := imul_nn (4543443226798830441/204800000000000000) (1138355435465268427/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (874197/262144) (887083/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (215/64) (6443/262144) (by norm_num) hx5
  have hc5r : (-4908447351/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-606733523/625000000) := cos_encl2 _ (215/64) (isub (-4908447351/5000000000) (-606733523/625000000) (imul_py (-976379007/1000000000) (-9760841/10000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-6638079/1250000000) (6638079/1250000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2400624213/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60000653/312500000) := sin_encl2 _ (215/64) (iadd (-2400624213/10000000000) (-60000653/312500000) (imul_py (-1080324429/5000000000) (-2159996251/10000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-47995071/2000000000) (47995071/2000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4908447351/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-606733523/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2400624213/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-60000653/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-316600111/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3053044069/10000000000) := imul_px (-316600111/1000000000) (-3053044069/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-193553541/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-301919427/5000000000) := imul_px (-193553541/2500000000) (-301919427/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (57123327/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (150295589/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1549882923/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (220215863/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1189933/4194304) := rpow_mid 6 (by norm_num) rp80 rp81 h1 h2
  have hx6r : (5058136981628162583/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2534622945171265597/102400000000000000) := imul_nn (5058136981628162583/204800000000000000) (2534622945171265597/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (766555/131072) (773669/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12033/2048) (3557/131072) (by norm_num) hx6
  have hc6r : (1133672891/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9287963933/10000000000) := cos_encl2 _ (12033/2048) (isub (1133672891/1250000000) (9287963933/10000000000) (imul_nn (2294245823/2500000000) (9180363769/10000000000) pt51.1 hd6.1 (by norm_num)) (imul_nx (-26900041/2500000000) (26900041/2500000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-84281923/200000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3714367183/10000000000) := sin_encl2 _ (12033/2048) (iadd (-84281923/200000000) (-3714367183/10000000000) (imul_py (-1982480837/5000000000) (-3963501659/10000000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-62283619/2500000000) (62283619/2500000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1133672891/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9287963933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-84281923/200000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3714367183/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (500393109/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2635015199/10000000000) := imul_nn (500393109/2000000000) (2635015199/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-298887019/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-512340177/5000000000) := imul_px (-298887019/2500000000) (-512340177/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (139379109/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (423311643/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (354334847/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (294369569/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4270813/16777216) := rpow_mid 7 (by norm_num) rp82 rp83 h1 h2
  have hx7r : (5493304350780511917/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3440855621068632723/128000000000000000) := imul_nn (5493304350780511917/204800000000000000) (3440855621068632723/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (886063/524288) (917201/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1761/1024) (15569/524288) (by norm_num) hx7
  have hc7r : (-11109193/62500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297370199/2500000000) := cos_encl2 _ (1761/1024) (isub (-11109193/62500000) (-297370199/2500000000) (imul_py (-185475369/1250000000) (-370787181/2500000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-36708491/1250000000) (36708491/1250000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (246022029/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1986673209/2000000000) := sin_encl2 _ (1761/1024) (iadd (246022029/250000000) (1986673209/2000000000) (imul_nn (9884943447/10000000000) (4944651879/5000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-44062287/10000000000) (44062287/10000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-11109193/62500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-297370199/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (246022029/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1986673209/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-226236753/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-146863183/5000000000) := imul_px (-226236753/5000000000) (-146863183/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (607518481/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2528640559/10000000000) := imul_nn (607518481/2500000000) (2528640559/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1167554337/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1546383389/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2784408771/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (741223767/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 8 (by norm_num) rp84 rp85 h1 h2
  have hx8r : (5870263472159537523/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14707890024307782071/512000000000000000) := imul_nn (5870263472159537523/204800000000000000) (14707890024307782071/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3701905/1048576) (3768175/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7295/2048) (33135/1048576) (by norm_num) hx8
  have hc8r : (-4629076511/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-44978243/50000000) := cos_encl2 _ (7295/2048) (isub (-4629076511/5000000000) (-44978243/50000000) (imul_py (-456458991/500000000) (-4562310901/5000000000) pt57.1 hd8.1 (by norm_num)) (imul_nx (-64486601/5000000000) (64486601/5000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-109247817/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-947727691/2500000000) := sin_encl2 _ (7295/2048) (iadd (-109247817/250000000) (-947727691/2500000000) (imul_py (-4081430611/10000000000) (-4079392833/10000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-288482069/10000000000) (288482069/10000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4629076511/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-44978243/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-109247817/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-947727691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-536388611/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-100903503/500000000) := imul_px (-536388611/2500000000) (-100903503/500000000) hp8 hc8 (by norm_num)
  have hi8 : (-202543327/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-850447127/10000000000) := imul_px (-202543327/2000000000) (-850447127/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (18955423/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (537348359/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (221461517/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (713917927/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (223691/1048576) := rpow_mid 9 (by norm_num) rp86 rp87 h1 h2
  have hx9r : (1550691245454376683/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15540969435505386103/512000000000000000) := imul_nn (1550691245454376683/51200000000000000) (15540969435505386103/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1351141/262144) (1368603/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (83/16) (8731/262144) (by norm_num) hx9
  have hc9r : (1068915639/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2435271869/5000000000) := cos_encl2 _ (83/16) (isub (1068915639/2500000000) (2435271869/5000000000) (imul_nn (4571834561/10000000000) (4574371733/10000000000) pt60.1 hd9.1 (by norm_num)) (imul_nx (-59234401/2000000000) (59234401/2000000000) pt60.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-904477401/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8530403/9765625) := sin_encl2 _ (83/16) (iadd (-904477401/1000000000) (-8530403/9765625) (imul_py (-8892419427/10000000000) (-1777497451/2000000000) pt60.2 hd9.1 (by norm_num)) (imul_px (-152354583/10000000000) (152354583/10000000000) pt60.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1068915639/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2435271869/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-904477401/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8530403/9765625) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (22033389/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (259756279/2500000000) := imul_nn (22033389/250000000) (259756279/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-96475341/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-900279541/5000000000) := imul_px (-96475341/500000000) (-900279541/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (107088979/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1056860917/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-39453671/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (527556313/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (415437/2097152) := rpow_mid 10 (by norm_num) rp88 rp89 h1 h2
  have hx10r : (650019771751954953/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8143092181376598237/256000000000000000) := imul_nn (650019771751954953/20480000000000000) (8143092181376598237/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (169511/524288) (206297/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (367/1024) (18393/524288) (by norm_num) hx10
  have hc10r : (9235777077/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (948765649/1000000000) := cos_encl2 _ (367/1024) (isub (9235777077/10000000000) (948765649/1000000000) (imul_nn (9358835443/10000000000) (2341149531/2500000000) pt63.1 hd10.1 (by norm_num)) (imul_px (-61529183/5000000000) (61529183/5000000000) pt63.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (198566421/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1918138201/5000000000) := sin_encl2 _ (367/1024) (iadd (198566421/625000000) (1918138201/5000000000) (imul_nn (3505590289/10000000000) (3507748849/10000000000) pt63.2 hd10.1 (by norm_num)) (imul_px (-328527553/10000000000) (328527553/10000000000) pt63.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9235777077/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (948765649/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (198566421/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1918138201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1764912421/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1879464889/10000000000) := imul_nn (1764912421/10000000000) (1879464889/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (303560677/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (379975119/5000000000) := imul_nn (303560677/5000000000) (379975119/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2835802211/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3993186723/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (44930667/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (113441429/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (388509/2097152) := rpow_mid 11 (by norm_num) rp90 rp91 h1 h2
  have hx11r : (3384629177553578091/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16960313264509187199/512000000000000000) := imul_nn (3384629177553578091/102400000000000000) (16960313264509187199/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (858253/524288) (896371/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3427/2048) (19059/524288) (by norm_num) hx11
  have hc11r : (-692625507/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-330675323/5000000000) := cos_encl2 _ (3427/2048) (isub (-692625507/5000000000) (-330675323/5000000000) (imul_py (-102363901/1000000000) (-20459253/200000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-90403001/2500000000) (90403001/2500000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9903686013/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9984681677/10000000000) := sin_encl2 _ (3427/2048) (iadd (9903686013/10000000000) (9984681677/10000000000) (imul_nn (3976359/4000000) (994747019/1000000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-37211487/10000000000) (37211487/10000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-692625507/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-330675323/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9903686013/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9984681677/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1002443/39062500) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-59006583/5000000000) := imul_px (-1002443/39062500) (-59006583/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (883620023/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1849717471/10000000000) := imul_nn (883620023/5000000000) (1849717471/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2579176803/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3875173557/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (554136679/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (732956067/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-23008843/200000000) (-29015739/400000000) hM hS11 (by norm_num)
  have e2 := imul_nn (30553278219/10000000000) (6328367019/1250000000) hT hI11 (by norm_num)
  have e3 := icmul (-11026873/39062500) (-649072413/5000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (26579956581/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (48603397851/10000000000) := iadd (26579956581/10000000000) (48603397851/10000000000) (iadd (29402836069/10000000000) (49901542677/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17775918249/5000000000) (10706680691/2000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-543990831/5000000000) (-623403763/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (9719820253/5000000000) (20346892181/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (197854351/125000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (35181744611/10000000000) := isub (197854351/125000000) (35181744611/10000000000) (isub (36175240261/10000000000) (54621385117/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (45/64) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (13/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (16595601/5000000000) (19046417/2500000000) hM hr11 (by norm_num)
  have u2 := imul_nn (4871990869/2000000000) (12776417649/5000000000) hT hi11 (by norm_num)
  have hY := iadd (24393145547/10000000000) (12814510483/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-354513967/1000000000) (-325342937/2000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-4393079/80000000) (-248518131/5000000000) hM hi11 (by norm_num)
  have hYI := isub (-190506463/625000000) (-107757981/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2133789063/10000000000) (-988769531/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-477631235123/2500000000) (-951006817817/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2799911499/500000000) (30219116211/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (22446265091/10000000000) (9805784847/2000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (2474057863/2500000000) (11179365443/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (32342496543/10000000000) (30104144839/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-775499303/5000000000) (-660852841/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-353393136121/10000000000) (-336131466493/10000000000) hw hi11 (by norm_num)
  have hZI := isub (334580467887/10000000000) (4409153541/125000000) g3 g4 (by norm_num)
  have hPR2 : (14010465011/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (7372589697/2000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (18901838499/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (39378010583/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (14010465011/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (18901838499/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (45/64) (23/32) (7073/512) (388509/2097152) (14010465011/10000000000) (18901838499/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3521/256) ≤ t) (h4 : t ≤ (14115/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3521/256) ≤ t ∧ t ≤ (14115/1024) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp92 rp93 h1 h2
  have hx2r : (1220285611374144147/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (978377245361617191/102400000000000000) := imul_nn (1220285611374144147/128000000000000000) (978377245361617191/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (852021/262144) (857547/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3339/1024) (2763/262144) (by norm_num) hx2
  have hc2r : (-4970814779/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-247900517/250000000) := cos_encl2 _ (3339/1024) (isub (-4970814779/5000000000) (-247900517/250000000) (imul_py (-124113761/125000000) (-4964274679/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-6264339/5000000000) (6264339/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-25866619/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-135494913/1250000000) := sin_encl2 _ (3339/1024) (iadd (-25866619/200000000) (-135494913/1250000000) (imul_py (-1188678141/10000000000) (-1188612113/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-104652809/10000000000) (104652809/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4970814779/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-247900517/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-25866619/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-135494913/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1208154177/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2948049901/5000000000) := imul_px (-1208154177/2000000000) (-2948049901/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-785858687/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-161131477/2500000000) := imul_px (-785858687/10000000000) (-161131477/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (791845823/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2051950099/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-785858687/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-161131477/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp94 rp95 h1 h2
  have hx3r : (1934106934198566869/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3101382490912584177/204800000000000000) := imul_nn (1934106934198566869/128000000000000000) (3101382490912584177/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2667407/1048576) (2702449/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1311/512) (17521/1048576) (by norm_num) hx3
  have hc3r : (-8450608041/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826600667/1000000000) := cos_encl2 _ (1311/512) (isub (-8450608041/10000000000) (-826600667/1000000000) (imul_py (-835889081/1000000000) (-8357723901/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-91717231/10000000000) (91717231/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5348546203/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5628655363/10000000000) := sin_encl2 _ (1311/512) (iadd (5348546203/10000000000) (5628655363/10000000000) (imul_nn (5488217649/10000000000) (5488983917/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-69835723/5000000000) (69835723/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8450608041/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-826600667/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5348546203/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5628655363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3836694387/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5801959/16000000) := imul_px (-3836694387/10000000000) (-5801959/16000000) hp3 hc3 (by norm_num)
  have hi3 : (469272029/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (511097671/2000000000) := imul_nn (469272029/2000000000) (511097671/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (15316841/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (477675823/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (780250729/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1910962447/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp96 rp97 h1 h2
  have hx4r : (2440571222749925559/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (195675449072198097/10240000000000000) := imul_nn (2440571222749925559/128000000000000000) (195675449072198097/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (227733/1048576) (271979/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (61/256) (22123/1048576) (by norm_num) hx4
  have hc4r : (483274481/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1953449887/2000000000) := cos_encl2 _ (61/256) (isub (483274481/500000000) (1953449887/2000000000) (imul_nn (9715288141/10000000000) (4858725457/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-49798521/10000000000) (49798521/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2154782451/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2565348001/10000000000) := sin_encl2 _ (61/256) (iadd (2154782451/10000000000) (2565348001/10000000000) (imul_nn (2359802561/10000000000) (2360327891/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-20502011/1000000000) (20502011/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (483274481/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1953449887/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2154782451/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2565348001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (427158141/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (360613361/1000000000) := imul_nn (427158141/1250000000) (360613361/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (761830307/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (473571793/5000000000) := imul_nn (761830307/10000000000) (473571793/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (221237491/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4083809433/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (464466353/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2858106033/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp98 rp99 h1 h2
  have hx5r : (5666830889677181007/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (454344322680397677/20480000000000000) := imul_nn (5666830889677181007/256000000000000000) (454344322680397677/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3446145/1048576) (3497599/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6781/2048) (25727/1048576) (by norm_num) hx5
  have hc5r : (-98981637/100000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4906224089/5000000000) := cos_encl2 _ (6781/2048) (isub (-98981637/100000000) (-4906224089/5000000000) (imul_py (-394271573/400000000) (-9853822553/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-66199/16000000) (66199/16000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-241020839/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1443982963/10000000000) := sin_encl2 _ (6781/2048) (iadd (-241020839/1250000000) (-1443982963/10000000000) (imul_py (-84316431/500000000) (-337164211/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-60459523/2500000000) (60459523/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-98981637/100000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4906224089/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-241020839/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1443982963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3112935651/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-733651197/2500000000) := imul_px (-3112935651/10000000000) (-733651197/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-75800157/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-431851383/10000000000) := imul_px (-75800157/1250000000) (-431851383/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (85372841/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (229840929/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1715930509/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (48525093/200000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp100 rp101 h1 h2
  have hx6r : (6308785091148693041/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1011627396326662347/40960000000000000) := imul_nn (6308785091148693041/256000000000000000) (1011627396326662347/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6075589/1048576) (6132539/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5961/1024) (28475/1048576) (by norm_num) hx6
  have hc6r : (2206942627/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4536554863/5000000000) := cos_encl2 _ (5961/1024) (isub (2206942627/2500000000) (4536554863/5000000000) (imul_nn (1789757941/2000000000) (8952090529/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-121019197/10000000000) (121019197/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-293722893/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4211719371/10000000000) := sin_encl2 _ (5961/1024) (iadd (-293722893/625000000) (-4211719371/10000000000) (imul_py (-2228232213/5000000000) (-4454821233/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-121550931/5000000000) (121550931/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2206942627/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4536554863/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-293722893/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4211719371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2302699841/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (500599261/2000000000) := imul_nn (2302699841/10000000000) (500599261/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-129646807/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1098615501/10000000000) := imul_px (-129646807/1000000000) (-1098615501/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1364782023/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (73044019/200000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (419462439/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1327639149/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp102 rp103 h1 h2
  have hx7r : (6851549634820468459/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1373326087696415973/51200000000000000) := imul_nn (6851549634820468459/256000000000000000) (1373326087696415973/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1710355/1048576) (1772269/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3401/2048) (30957/1048576) (by norm_num) hx7
  have hc7r : (-1191311783/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-602844523/10000000000) := cos_encl2 _ (3401/2048) (isub (-1191311783/10000000000) (-602844523/10000000000) (imul_py (-89727367/1000000000) (-224220659/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-294038113/10000000000) (294038113/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (99288331/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4993076883/5000000000) := sin_encl2 _ (3401/2048) (iadd (99288331/100000000) (4993076883/5000000000) (imul_nn (4977661609/5000000000) (311239489/312500000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-13245059/5000000000) (13245059/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1191311783/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-602844523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (99288331/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4993076883/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-14708943/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-28016347/2000000000) := imul_px (-14708943/500000000) (-28016347/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1153571211/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2465950027/10000000000) := imul_nn (1153571211/5000000000) (2465950027/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1217692593/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (702423843/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2726604861/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (474198647/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp104 rp105 h1 h2
  have hx8r : (7321713668251410421/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5870263472164692321/204800000000000000) := imul_nn (7321713668251410421/256000000000000000) (5870263472164692321/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1817909/524288) (1851083/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3583/1024) (16587/524288) (by norm_num) hx8
  have hc8r : (-947867661/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9252611173/10000000000) := cos_encl2 _ (3583/1024) (isub (-947867661/1000000000) (-9252611173/10000000000) (imul_py (-374719521/400000000) (-4681649879/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-22137717/2000000000) (22137717/2000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-759012471/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-800139437/2500000000) := sin_encl2 _ (3583/1024) (iadd (-759012471/2000000000) (-800139437/2500000000) (imul_py (-3498685521/10000000000) (-1748467291/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-148188417/5000000000) (148188417/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-947867661/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9252611173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-759012471/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-800139437/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-531608663/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1945120679/10000000000) := imul_px (-531608663/2500000000) (-1945120679/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-851379621/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-168208491/2500000000) := imul_px (-851379621/10000000000) (-168208491/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (154475267/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (195874817/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (46880631/250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (780188803/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp106 rp107 h1 h2
  have hx9r : (1934106934199383741/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6202764981822664353/204800000000000000) := imul_nn (1934106934199383741/64000000000000000) (6202764981822664353/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5334815/1048576) (5404897/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1311/256) (35041/1048576) (by norm_num) hx9
  have hc9r : (3665339049/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (428086409/1000000000) := cos_encl2 _ (1311/256) (isub (3665339049/10000000000) (428086409/1000000000) (imul_nn (1985996013/5000000000) (3974211113/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-306652977/10000000000) (306652977/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1861834489/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9038430621/10000000000) := sin_encl2 _ (1311/256) (iadd (-1861834489/2000000000) (-9038430621/10000000000) (imul_py (-9176363443/10000000000) (-9171239623/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-66404501/5000000000) (66404501/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3665339049/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (428086409/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1861834489/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9038430621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (705394233/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (882409021/10000000000) := imul_nn (705394233/10000000000) (882409021/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-239860971/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-434861329/2500000000) := imul_px (-239860971/1250000000) (-434861329/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (1014344767/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2449407557/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-682227/156250000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (172663737/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1603025/8388608) := rpow_mid 10 (by norm_num) rp108 rp109 h1 h2
  have hx10r : (810740211242874031/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3250098858762354987/102400000000000000) := imul_nn (810740211242874031/25600000000000000) (3250098858762354987/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (33241/131072) (42407/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (591/2048) (4583/131072) (by norm_num) hx10
  have hc10r : (9481139043/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9686012921/10000000000) := cos_encl2 _ (591/2048) (isub (9481139043/10000000000) (9686012921/10000000000) (imul_nn (1197580737/1250000000) (2396626517/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-99506853/10000000000) (99506853/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (627230027/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (795263503/2500000000) := sin_encl2 _ (591/2048) (iadd (627230027/2500000000) (795263503/2500000000) (imul_nn (177757327/625000000) (355732111/1250000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-83799281/2500000000) (83799281/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9481139043/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9686012921/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (627230027/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (795263503/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (337201973/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (370190641/2000000000) := imul_nn (337201973/2000000000) (370190641/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (446155681/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (75985627/1250000000) := imul_nn (446155681/10000000000) (75985627/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (337544329/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2150180381/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (402493153/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (62162341/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (187111/1048576) := rpow_mid 11 (by norm_num) rp110 rp111 h1 h2
  have hx11r : (4221494627759882557/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6769258355112319449/204800000000000000) := imul_nn (4221494627759882557/128000000000000000) (6769258355112319449/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (102503/65536) (107289/65536) hx11r (by norm_num)
  have hd11 := dtrig _ (1639/1024) (2393/65536) (by norm_num) hx11
  have hc11r : (-662832867/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6732733/1000000000) := cos_encl2 _ (1639/1024) (isub (-662832867/10000000000) (6732733/1000000000) (imul_py (-5957041/200000000) (-297653487/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-364980817/10000000000) (364980817/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4989011931/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5003219539/5000000000) := sin_encl2 _ (1639/1024) (iadd (4989011931/5000000000) (5003219539/5000000000) (imul_nn (2497224929/2500000000) (1249445403/1250000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-5437927/5000000000) (5437927/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-662832867/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (6732733/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4989011931/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5003219539/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-3696183/312500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (1501761/1250000000) := imul_px (-3696183/312500000) (1501761/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (1651960511/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1785578559/10000000000) := imul_nn (1651960511/10000000000) (1785578559/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (322759597/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (86247497/200000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (64201677/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3774773471/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1212855427/10000000000) (-322759597/5000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (28256763089/10000000000) (13008038951/2500000000) hT hI11 (by norm_num)
  have e3 := icmul (-40658013/312500000) (16519371/1250000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (12871425623/5000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (25759395789/5000000000) := iadd (12871425623/5000000000) (25759395789/5000000000) (iadd (13521953831/5000000000) (5138663661/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (35513641907/10000000000) (59442549813/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-1061655039/10000000000) (-64201677/1250000000) hM hI11 (by norm_num)
  have f3 := icmul (18171565621/10000000000) (19641364149/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (8192945587/5000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (42332639231/10000000000) := isub (8192945587/5000000000) (42332639231/10000000000) (isub (36027255323/10000000000) (15126051213/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-3378963/10000000000) (33265647/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (5680227499/2500000000) (3076591963/1250000000) hT hi11 (by norm_num)
  have hY := iadd (22717531033/10000000000) (24646001351/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1630363221/10000000000) (41401087/2500000000) hT hr11 (by norm_num)
  have v2 := imul_py (-50219397/1000000000) (-412990127/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-608686547/5000000000) (333899159/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-27/128) (-23/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1902145471573/10000000000) (-1893496246337/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (60173339843/10000000000) (34460449219/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-2285254309/10000000000) (11249084409/5000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (9940398123/10000000000) (3076591963/2500000000) hwi hi11 (by norm_num)
  have hZ := iadd (3827571907/5000000000) (3480453667/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-815181611/10000000000) (41401087/5000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-169821508507/5000000000) (-312798102667/10000000000) hw hi11 (by norm_num)
  have hZI := isub (9749466283/312500000) (84931454797/2500000000) g3 g4 (by norm_num)
  have hPR2 : (13477844083/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (8084739359/2000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1150968687/625000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (45515006227/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13477844083/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1150968687/625000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (23/32) (3/4) (14115/1024) (187111/1048576) (13477844083/10000000000) (1150968687/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (14115/1024) ≤ t) (h4 : t ≤ (7073/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14115/1024) ≤ t ∧ t ≤ (7073/512) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp92 rp93 h1 h2
  have hx2r : (978377245359048261/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2451315004053389441/256000000000000000) := imul_nn (978377245359048261/102400000000000000) (2451315004053389441/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3430113/1048576) (3452191/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6721/2048) (11039/1048576) (by norm_num) hx2
  have hc2r : (-9916662381/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4943351093/5000000000) := cos_encl2 _ (6721/2048) (isub (-9916662381/10000000000) (-4943351093/5000000000) (imul_py (-2475489161/2500000000) (-9901407923/10000000000) pt39.1 hd2.1 (by norm_num)) (imul_nx (-14705737/10000000000) (14705737/10000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1501117107/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-258510361/2000000000) := sin_encl2 _ (6721/2048) (iadd (-1501117107/10000000000) (-258510361/2000000000) (imul_py (-1396873161/10000000000) (-1396795751/10000000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-52121973/5000000000) (52121973/5000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9916662381/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4943351093/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1501117107/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-258510361/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3012800117/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-235146677/400000000) := imul_px (-3012800117/5000000000) (-235146677/400000000) hp2 hc2 (by norm_num)
  have hi2 : (-182422901/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-384277861/5000000000) := imul_px (-182422901/2000000000) (-384277861/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1987199883/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (164853323/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-182422901/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-384277861/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp94 rp95 h1 h2
  have hx3r : (1550691245453721747/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7770484717755829927/512000000000000000) := imul_nn (1550691245453721747/102400000000000000) (7770484717755829927/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1351141/524288) (1368603/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (83/32) (8731/524288) (by norm_num) hx3
  have hc3r : (-8623238487/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8448580917/10000000000) := cos_encl2 _ (83/32) (isub (-8623238487/10000000000) (-8448580917/10000000000) (imul_py (-2134125387/2500000000) (-266728683/312500000) pt42.1 hd3.1 (by norm_num)) (imul_px (-86736939/10000000000) (86736939/10000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2532793567/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1070125423/2000000000) := sin_encl2 _ (83/32) (iadd (2532793567/5000000000) (1070125423/2000000000) (imul_nn (1041549203/2000000000) (2604234117/5000000000) pt42.2 hd3.1 (by norm_num)) (imul_nx (-142158881/10000000000) (142158881/10000000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8623238487/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8448580917/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2532793567/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1070125423/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3915071027/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-370631809/1000000000) := imul_px (-3915071027/10000000000) (-370631809/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (555557123/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2429259637/10000000000) := imul_nn (555557123/2500000000) (2429259637/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (59328739/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (83002997/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1310113987/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (332140783/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp96 rp97 h1 h2
  have hx4r : (1956754490719409217/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (490263000810363847/25600000000000000) := imul_nn (1956754490719409217/102400000000000000) (490263000810363847/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271791/1048576) (315985/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (287/1024) (22097/1048576) (by norm_num) hx4
  have hc4r : (9549371829/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (966809111/1000000000) := cos_encl2 _ (287/1024) (isub (9549371829/10000000000) (966809111/1000000000) (imul_nn (384306583/400000000) (2402449591/2500000000) pt45.1 hd4.1 (by norm_num)) (imul_px (-29146373/5000000000) (29146373/5000000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1281529747/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2968694831/10000000000) := sin_encl2 _ (287/1024) (iadd (1281529747/5000000000) (2968694831/10000000000) (imul_nn (345696257/1250000000) (2766184269/10000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-101255281/5000000000) (101255281/5000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9549371829/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (966809111/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1281529747/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2968694831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3376211307/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (713904739/2000000000) := imul_nn (3376211307/10000000000) (713904739/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (113272247/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (274015481/2500000000) := imul_nn (113272247/1250000000) (274015481/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1717770023/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (99613467/250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2216291963/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2756765839/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp98 rp99 h1 h2
  have hx5r : (4543443226798830441/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1138355435465268427/51200000000000000) := imul_nn (4543443226798830441/204800000000000000) (1138355435465268427/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (874197/262144) (887083/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (215/64) (6443/262144) (by norm_num) hx5
  have hc5r : (-4908447351/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-606733523/625000000) := cos_encl2 _ (215/64) (isub (-4908447351/5000000000) (-606733523/625000000) (imul_py (-976379007/1000000000) (-9760841/10000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-6638079/1250000000) (6638079/1250000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2400624213/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60000653/312500000) := sin_encl2 _ (215/64) (iadd (-2400624213/10000000000) (-60000653/312500000) (imul_py (-1080324429/5000000000) (-2159996251/10000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-47995071/2000000000) (47995071/2000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4908447351/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-606733523/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2400624213/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-60000653/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3087376853/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2903288671/10000000000) := imul_px (-3087376853/10000000000) (-2903288671/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-377493691/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-574219849/10000000000) := imul_px (-377493691/5000000000) (-574219849/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (348163193/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1081250009/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1461304581/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (218254599/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp100 rp101 h1 h2
  have hx6r : (5058136981628162583/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2534622945171265597/102400000000000000) := imul_nn (5058136981628162583/204800000000000000) (2534622945171265597/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (766555/131072) (773669/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12033/2048) (3557/131072) (by norm_num) hx6
  have hc6r : (1133672891/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9287963933/10000000000) := cos_encl2 _ (12033/2048) (isub (1133672891/1250000000) (9287963933/10000000000) (imul_nn (2294245823/2500000000) (9180363769/10000000000) pt51.1 hd6.1 (by norm_num)) (imul_nx (-26900041/2500000000) (26900041/2500000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-84281923/200000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3714367183/10000000000) := sin_encl2 _ (12033/2048) (iadd (-84281923/200000000) (-3714367183/10000000000) (imul_py (-1982480837/5000000000) (-3963501659/10000000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-62283619/2500000000) (62283619/2500000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1133672891/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9287963933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-84281923/200000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3714367183/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2365723833/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (640567019/2500000000) := imul_nn (2365723833/10000000000) (640567019/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-290635389/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-968882541/10000000000) := imul_px (-290635389/2500000000) (-968882541/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1356943513/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (728703617/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11950521/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1213663449/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp102 rp103 h1 h2
  have hx7r : (5493304350780511917/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3440855621068632723/128000000000000000) := imul_nn (5493304350780511917/204800000000000000) (3440855621068632723/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (886063/524288) (917201/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1761/1024) (15569/524288) (by norm_num) hx7
  have hc7r : (-11109193/62500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297370199/2500000000) := cos_encl2 _ (1761/1024) (isub (-11109193/62500000) (-297370199/2500000000) (imul_py (-185475369/1250000000) (-370787181/2500000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-36708491/1250000000) (36708491/1250000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (246022029/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1986673209/2000000000) := sin_encl2 _ (1761/1024) (iadd (246022029/250000000) (1986673209/2000000000) (imul_nn (9884943447/10000000000) (4944651879/5000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-44062287/10000000000) (44062287/10000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-11109193/62500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-297370199/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (246022029/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1986673209/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-21946159/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-276397193/10000000000) := imul_px (-21946159/500000000) (-276397193/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (571676303/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (245291479/1000000000) := imul_nn (571676303/2500000000) (245291479/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (1137481923/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (841780223/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2585468237/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3666578239/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp104 rp105 h1 h2
  have hx8r : (5870263472159537523/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14707890024307782071/512000000000000000) := imul_nn (5870263472159537523/204800000000000000) (14707890024307782071/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3701905/1048576) (3768175/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7295/2048) (33135/1048576) (by norm_num) hx8
  have hc8r : (-4629076511/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-44978243/50000000) := cos_encl2 _ (7295/2048) (isub (-4629076511/5000000000) (-44978243/50000000) (imul_py (-456458991/500000000) (-4562310901/5000000000) pt57.1 hd8.1 (by norm_num)) (imul_nx (-64486601/5000000000) (64486601/5000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-109247817/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-947727691/2500000000) := sin_encl2 _ (7295/2048) (iadd (-109247817/250000000) (-947727691/2500000000) (imul_py (-4081430611/10000000000) (-4079392833/10000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-288482069/10000000000) (288482069/10000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4629076511/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-44978243/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-109247817/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-947727691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2076962661/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-945550493/5000000000) := imul_px (-2076962661/10000000000) (-945550493/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-245085209/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-796940321/10000000000) := imul_px (-245085209/2500000000) (-796940321/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (39600237/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (738009953/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1605127401/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1434818959/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp106 rp107 h1 h2
  have hx9r : (1550691245454376683/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15540969435505386103/512000000000000000) := imul_nn (1550691245454376683/51200000000000000) (15540969435505386103/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1351141/262144) (1368603/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (83/16) (8731/262144) (by norm_num) hx9
  have hc9r : (1068915639/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2435271869/5000000000) := cos_encl2 _ (83/16) (isub (1068915639/2500000000) (2435271869/5000000000) (imul_nn (4571834561/10000000000) (4574371733/10000000000) pt60.1 hd9.1 (by norm_num)) (imul_nx (-59234401/2000000000) (59234401/2000000000) pt60.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-904477401/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8530403/9765625) := sin_encl2 _ (83/16) (iadd (-904477401/1000000000) (-8530403/9765625) (imul_py (-8892419427/10000000000) (-1777497451/2000000000) pt60.2 hd9.1 (by norm_num)) (imul_px (-152354583/10000000000) (152354583/10000000000) pt60.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1068915639/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2435271869/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-904477401/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8530403/9765625) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (205712737/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (100395893/1000000000) := imul_nn (205712737/2500000000) (100395893/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-932193829/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1681075647/10000000000) := imul_px (-932193829/5000000000) (-1681075647/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1020852133/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (619994709/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-259260257/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1188562271/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1603025/8388608) := rpow_mid 10 (by norm_num) rp108 rp109 h1 h2
  have hx10r : (650019771751954953/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8143092181376598237/256000000000000000) := imul_nn (650019771751954953/20480000000000000) (8143092181376598237/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (169511/524288) (206297/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (367/1024) (18393/524288) (by norm_num) hx10
  have hc10r : (9235777077/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (948765649/1000000000) := cos_encl2 _ (367/1024) (isub (9235777077/10000000000) (948765649/1000000000) (imul_nn (9358835443/10000000000) (2341149531/2500000000) pt63.1 hd10.1 (by norm_num)) (imul_px (-61529183/5000000000) (61529183/5000000000) pt63.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (198566421/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1918138201/5000000000) := sin_encl2 _ (367/1024) (iadd (198566421/625000000) (1918138201/5000000000) (imul_nn (3505590289/10000000000) (3507748849/10000000000) pt63.2 hd10.1 (by norm_num)) (imul_px (-328527553/10000000000) (328527553/10000000000) pt63.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9235777077/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (948765649/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (198566421/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1918138201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (410594423/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (181304819/1000000000) := imul_nn (410594423/2500000000) (181304819/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (282484999/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (91636881/1250000000) := imul_nn (282484999/5000000000) (91636881/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (106529193/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2146513513/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (305709741/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1921657319/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (187111/1048576) := rpow_mid 11 (by norm_num) rp110 rp111 h1 h2
  have hx11r : (3384629177553578091/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16960313264509187199/512000000000000000) := imul_nn (3384629177553578091/102400000000000000) (16960313264509187199/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (858253/524288) (896371/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3427/2048) (19059/524288) (by norm_num) hx11
  have hc11r : (-692625507/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-330675323/5000000000) := cos_encl2 _ (3427/2048) (isub (-692625507/5000000000) (-330675323/5000000000) (imul_py (-102363901/1000000000) (-20459253/200000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-90403001/2500000000) (90403001/2500000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9903686013/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9984681677/10000000000) := sin_encl2 _ (3427/2048) (iadd (9903686013/10000000000) (9984681677/10000000000) (imul_nn (3976359/4000000) (994747019/1000000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-37211487/10000000000) (37211487/10000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-692625507/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-330675323/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9903686013/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9984681677/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-49437657/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-54746569/5000000000) := imul_px (-49437657/2000000000) (-54746569/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (327930629/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (222712013/1250000000) := imul_nn (327930629/2000000000) (222712013/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (120802077/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (65367717/156250000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (972681443/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3703353423/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2812281/16777216) := rpow_mid 12 (by norm_num) rp112 rp113 h1 h2
  have hx12r : (7014891472348878849/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17575744733956840189/512000000000000000) := imul_nn (7014891472348878849/204800000000000000) (17575744733956840189/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1487059/524288) (1526573/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (2943/1024) (19757/524288) (by norm_num) hx12
  have hc12r : (-9743794741/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9537685981/10000000000) := cos_encl2 _ (2943/1024) (isub (-9743794741/10000000000) (-9537685981/10000000000) (imul_py (-9644164149/10000000000) (-9637316573/10000000000) pt69.1 hd12.1 (by norm_num)) (imul_px (-194591/19531250) (194591/19531250) pt69.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (569644093/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (93978283/312500000) := sin_encl2 _ (2943/1024) (iadd (569644093/2500000000) (93978283/312500000) (imul_nn (1321001053/5000000000) (1321939661/5000000000) pt69.2 hd12.1 (by norm_num)) (imul_nx (-181712867/5000000000) (181712867/5000000000) pt69.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9743794741/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9537685981/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (569644093/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (93978283/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-408325923/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-739650617/5000000000) := imul_px (-408325923/2500000000) (-739650617/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (353408661/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (504099541/10000000000) := imul_nn (353408661/10000000000) (504099541/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (97842231/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1352116327/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2298771547/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1051863241/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-380282717/5000000000) (-97842231/5000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (61888047/19531250) (58123661747/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-1224977769/625000000) (-2218951851/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (5663235163/5000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (40176362477/10000000000) := iadd (5663235163/5000000000) (40176362477/10000000000) (iadd (3092611463/1000000000) (11585595457/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2157879829/2000000000) (18678747619/5000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-1183346147/10000000000) (-287346443/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (1060225983/2500000000) (1512298623/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (5314897539/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (34299937453/10000000000) := isub (5314897539/10000000000) (34299937453/10000000000) (isub (11364092031/10000000000) (7708168277/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (92456327/2500000000) (57420833/1250000000) hM hr12 (by norm_num)
  have u2 := imul_nn (2435724243/5000000000) (174096487/250000000) hT hi12 (by norm_num)
  have hY := iadd (2620636897/5000000000) (231975817/312500000) u1 u2 (by norm_num)
  have v1 := imul_px (-22563197293/10000000000) (-20390954021/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-35444499/2500000000) (-17670433/2000000000) hM hi12 (by norm_num)
  have hYI := isub (-2809355641/1250000000) (-809967041/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-27/128) (-23/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1910500526429/10000000000) (-475458242893/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (15076446533/2500000000) (7073/1024) hT h2s (by norm_num)
  have g1 := imul_nx (28133838617/1000000000) (312042756339/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (266407339/1250000000) (174096487/500000000) hwi hi12 (by norm_num)
  have hZ := iadd (141734822441/5000000000) (315524686079/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-11281598647/10000000000) (-557565149/625000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-48154121923/5000000000) (-8401553049/1250000000) hw hi12 (by norm_num)
  have hZI := isub (11186165149/2000000000) (43693600731/5000000000) g3 g4 (by norm_num)
  have hPR2 : (4791698227/5000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (19873434617/5000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (15827894063/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (46144215583/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4791698227/5000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (15827894063/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (23/32) (3/4) (7073/512) (2812281/16777216) (4791698227/5000000000) (15827894063/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (45/64)) (h3 : (7073/512) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7073/512) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-19/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (2451315004046953011/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (2451315004046953011/256000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1726071/524288) (1737097/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1691/512) (5513/524288) (by norm_num) hx2
  have hc2r : (-9887318589/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9853030583/10000000000) := cos_encl2 _ (1691/512) (isub (-9887318589/10000000000) (-9853030583/10000000000) (imul_py (-987044743/1000000000) (-4934950871/5000000000) pt114.1 hd2.1 (by norm_num)) (imul_nx (-16871159/10000000000) (16871159/10000000000) pt114.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1708242269/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-30011477/200000000) := sin_encl2 _ (1691/512) (iadd (-1708242269/10000000000) (-30011477/200000000) (imul_py (-1604452411/10000000000) (-401090927/2500000000) pt114.2 hd2.1 (by norm_num)) (imul_nx (-51894929/5000000000) (51894929/5000000000) pt114.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9887318589/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9853030583/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1708242269/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-30011477/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6139323461/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1513031647/2500000000) := imul_px (-6139323461/10000000000) (-1513031647/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1060697271/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-460856323/5000000000) := imul_px (-1060697271/10000000000) (-460856323/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3860676539/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (986968353/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1060697271/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-460856323/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (3885242358871474997/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (3885242358871474997/256000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (684271/262144) (693009/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (1345/512) (4369/262144) (by norm_num) hx3
  have hc3r : (-1098342213/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1724291511/2000000000) := cos_encl2 _ (1345/512) (isub (-1098342213/1250000000) (-1724291511/2000000000) (imul_py (-1740940421/2000000000) (-4351746577/5000000000) pt115.1 hd3.1 (by norm_num)) (imul_px (-82035599/10000000000) (82035599/10000000000) pt115.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2388225619/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5067287169/10000000000) := sin_encl2 _ (1345/512) (iadd (2388225619/5000000000) (5067287169/10000000000) (imul_nn (4921527393/10000000000) (2461105507/5000000000) pt115.2 hd3.1 (by norm_num)) (imul_nx (-29015231/2000000000) (29015231/2000000000) pt115.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1098342213/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1724291511/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2388225619/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5067287169/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4128639381/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-995507817/2500000000) := imul_px (-4128639381/10000000000) (-995507817/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (441224191/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (595243709/2500000000) := imul_nn (441224191/2000000000) (595243709/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-133981421/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1067433/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (286355921/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (145926219/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (4902630008097194967/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (4902630008097194967/256000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (39481/131072) (44999/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (165/512) (2759/131072) (by norm_num) hx4
  have hc4r : (2354108589/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1193983767/1250000000) := cos_encl2 _ (165/512) (isub (2354108589/2500000000) (1193983767/1250000000) (imul_nn (4741550783/5000000000) (4742601463/5000000000) pt116.1 hd4.1 (by norm_num)) (imul_px (-6666721/1000000000) (6666721/1000000000) pt116.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1483401599/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (673364481/2000000000) := sin_encl2 _ (165/512) (iadd (1483401599/5000000000) (673364481/2000000000) (imul_nn (3166461973/10000000000) (316716363/1000000000) pt116.2 hd4.1 (by norm_num)) (imul_px (-7986351/400000000) (7986351/400000000) pt116.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2354108589/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1193983767/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1483401599/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (673364481/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (888183899/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3682751071/10000000000) := imul_nn (888183899/2500000000) (3682751071/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (559674019/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (649044043/5000000000) := imul_nn (559674019/5000000000) (649044043/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1642386377/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (729718643/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1132385861/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (689337569/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (11383554354639790191/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (11383554354639790191/512000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1774049/524288) (1799711/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1745/512) (12831/524288) (by norm_num) hx5
  have hc5r : (-606948273/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9579327793/10000000000) := cos_encl2 _ (1745/512) (isub (-606948273/625000000) (-9579327793/10000000000) (imul_py (-4823347261/5000000000) (-9643805639/10000000000) pt117.1 hd5.1 (by norm_num)) (imul_nx (-32238923/5000000000) (32238923/5000000000) pt117.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2870717209/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-599439359/2500000000) := sin_encl2 _ (1745/512) (iadd (-2870717209/10000000000) (-599439359/2500000000) (imul_py (-1317315909/5000000000) (-2633842827/10000000000) pt117.2 hd5.1 (by norm_num)) (imul_nx (-236085391/10000000000) (236085391/10000000000) pt117.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-606948273/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9579327793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2870717209/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-599439359/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-321166337/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1544690827/5000000000) := imul_px (-321166337/1000000000) (-1544690827/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-949398997/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-386644449/5000000000) := imul_px (-949398997/10000000000) (-386644449/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (9138673/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (559211561/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (52614909/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (992030689/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (12673114725843426833/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (12673114725843426833/512000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6189227/1048576) (6246229/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (759/128) (28501/1048576) (by norm_num) hx6
  have hc6r : (9284115801/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2368942557/2500000000) := cos_encl2 _ (759/128) (isub (9284115801/10000000000) (2368942557/2500000000) (imul_nn (2344552561/2500000000) (1876335157/2000000000) pt118.1 hd6.1 (by norm_num)) (imul_nx (-94094443/10000000000) (94094443/10000000000) pt118.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-464601841/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3205535451/10000000000) := sin_encl2 _ (759/128) (iadd (-464601841/1250000000) (-3205535451/10000000000) (imul_py (-1730907239/5000000000) (-3460535701/10000000000) pt118.2 hd6.1 (by norm_num)) (imul_px (-1020001/40000000) (1020001/40000000) pt118.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9284115801/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2368942557/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-464601841/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3205535451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (658480177/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2764622177/10000000000) := imul_nn (658480177/2500000000) (2764622177/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1084406669/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-113677037/1250000000) := imul_px (-1084406669/10000000000) (-113677037/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (676757523/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1661916869/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (28870757/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (537322541/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (13763422484261622667/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (13763422484261622667/512000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1833731/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1821/1024) (30973/1048576) (by norm_num) hx7
  have hc7r : (-587355077/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354086749/2000000000) := cos_encl2 _ (1821/1024) (isub (-587355077/2500000000) (-354086749/2000000000) (imul_py (-16096691/78125000) (-411895521/2000000000) pt119.1 hd7.1 (by norm_num)) (imul_px (-14452193/500000000) (14452193/500000000) pt119.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2430078007/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9846300379/10000000000) := sin_encl2 _ (1821/1024) (iadd (2430078007/2500000000) (9846300379/10000000000) (imul_nn (9781171747/10000000000) (489272033/500000000) pt119.2 hd7.1 (by norm_num)) (imul_nx (-60859719/10000000000) (60859719/10000000000) pt119.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-587355077/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-354086749/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2430078007/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9846300379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-308266317/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-450681603/10000000000) := imul_px (-308266317/5000000000) (-450681603/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2474402569/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1291928371/5000000000) := imul_nn (2474402569/10000000000) (1291928371/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1045248729/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (574630427/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (21642949/80000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (57164091/156250000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp58 rp59 h1 h2
  have hx8r : (14707890024294866773/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (14707890024294866773/512000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3767991/1048576) (3834185/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (29/8) (33097/1048576) (by norm_num) hx8
  have hc8r : (-4500435661/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-870304481/1000000000) := cos_encl2 _ (29/8) (isub (-4500435661/5000000000) (-870304481/1000000000) (imul_py (-8854163353/10000000000) (-8849752779/10000000000) pt120.1 hd8.1 (by norm_num)) (imul_nx (-146707969/10000000000) (146707969/10000000000) pt120.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2463729279/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6985923/16000000) := sin_encl2 _ (29/8) (iadd (-2463729279/5000000000) (-6985923/16000000) (imul_py (-4647987881/10000000000) (-580709069/1250000000) pt120.2 hd8.1 (by norm_num)) (imul_nx (-279470677/10000000000) (279470677/10000000000) pt120.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4500435661/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-870304481/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2463729279/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6985923/16000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1077408721/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-252113359/1250000000) := imul_px (-1077408721/5000000000) (-252113359/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-589819211/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1011855363/10000000000) := imul_px (-589819211/5000000000) (-1011855363/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-4019999/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (856245263/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1525730203/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2646646461/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp61 rp62 h1 h2
  have hx9r : (3885242358873115933/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (3885242358873115933/128000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5474169/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1345/256) (34951/1048576) (by norm_num) hx9
  have hc9r : (1216468613/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2719998877/5000000000) := cos_encl2 _ (1345/256) (isub (1216468613/2500000000) (2719998877/5000000000) (imul_nn (5151504459/10000000000) (5154367747/10000000000) pt121.1 hd9.1 (by norm_num)) (imul_nx (-285630007/10000000000) (285630007/10000000000) pt121.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2185270209/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8392711101/10000000000) := sin_encl2 _ (1345/256) (iadd (-2185270209/2500000000) (-8392711101/10000000000) (imul_py (-1713855223/2000000000) (-4282257911/5000000000) pt121.2 hd9.1 (by norm_num)) (imul_px (-171804721/10000000000) (171804721/10000000000) pt121.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1216468613/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2719998877/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2185270209/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8392711101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (519013787/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (150129943/1250000000) := imul_nn (519013787/5000000000) (150129943/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-482462687/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-895200403/5000000000) := imul_px (-482462687/2500000000) (-895200403/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (97370759/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2057284807/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-80824109/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (171249131/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (1628618436274026703/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (1628618436274026703/51200000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (102951/262144) (121305/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (219/512) (9177/262144) (by norm_num) hx10
  have hc10r : (8948288679/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (924429353/1000000000) := cos_encl2 _ (219/512) (isub (8948288679/10000000000) (924429353/1000000000) (imul_nn (227337583/250000000) (9099078889/10000000000) pt122.1 hd10.1 (by norm_num)) (imul_px (-145214641/10000000000) (145214641/10000000000) pt122.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3827025993/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2233319691/5000000000) := sin_encl2 _ (219/512) (iadd (3827025993/10000000000) (2233319691/5000000000) (imul_nn (4145561787/10000000000) (1037025897/2500000000) pt122.2 hd10.1 (by norm_num)) (imul_px (-159267897/5000000000) (159267897/5000000000) pt122.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8948288679/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (924429353/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3827025993/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2233319691/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (443153931/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (118646269/625000000) := imul_nn (443153931/2500000000) (118646269/625000000) hp10 hc10 (by norm_num)
  have hi10 : (758116629/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (917236297/10000000000) := imul_nn (758116629/10000000000) (917236297/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1373161657/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3955625111/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (88499021/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (55421311/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp67 rp68 h1 h2
  have hx11r : (8480156632248125341/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33994961282475151551/1024000000000000000) := imul_nn (8480156632248125341/256000000000000000) (33994961282475151551/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1792731/1048576) (1869093/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (447/256) (38181/1048576) (by norm_num) hx11
  have hc11r : (-262819027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-346077961/2500000000) := cos_encl2 _ (447/256) (isub (-262819027/1250000000) (-346077961/2500000000) (imul_py (-348802021/2000000000) (-348570791/2000000000) pt123.1 hd11.1 (by norm_num)) (imul_px (-358542111/10000000000) (358542111/10000000000) pt123.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9776716141/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9910250429/10000000000) := sin_encl2 _ (447/256) (iadd (9776716141/10000000000) (9910250429/10000000000) (imul_nn (4920109727/5000000000) (2461686779/2500000000) pt123.2 hd11.1 (by norm_num)) (imul_nx (-63503313/10000000000) (63503313/10000000000) pt123.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-262819027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-346077961/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9776716141/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9910250429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-404379989/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-4007047/156250000) := imul_px (-404379989/10000000000) (-4007047/156250000) hp11 hc11 (by norm_num)
  have hi11 : (113199237/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (953010091/5000000000) := imul_nn (113199237/625000000) (953010091/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (93677733/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3699174103/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (541295969/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1839751067/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp70 rp71 h1 h2
  have hx12r : (17575744733943896599/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35228521574057136061/1024000000000000000) := imul_nn (17575744733943896599/512000000000000000) (35228521574057136061/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3052933/1048576) (3132027/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (755/256) (39547/1048576) (by norm_num) hx12
  have hc12r : (-1977527683/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1947288681/2000000000) := cos_encl2 _ (755/256) (isub (-1977527683/2000000000) (-1947288681/2000000000) (imul_py (-4907765679/5000000000) (-4904275231/5000000000) pt124.1 hd12.1 (by norm_num)) (imul_px (-72107057/10000000000) (72107057/10000000000) pt124.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1540343327/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (570521949/2500000000) := sin_encl2 _ (755/256) (iadd (1540343327/10000000000) (570521949/2500000000) (imul_nn (955267841/5000000000) (1911895441/10000000000) pt124.2 hd12.1 (by norm_num)) (imul_nx (-74038471/2000000000) (74038471/2000000000) pt124.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1977527683/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1947288681/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1540343327/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (570521949/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-447812109/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-169668269/1000000000) := imul_px (-447812109/2500000000) (-169668269/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (13421091/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (103355979/2500000000) := imul_nn (13421091/500000000) (103355979/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (550694889/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2002491413/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (38025089/156250000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (81858521/200000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1381809/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2876631/16777216) := rpow_mid 13 (by norm_num) rp126 rp127 h1 h2
  have hx13r : (18141886805318816727/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3636328704074487011/102400000000000000) := imul_nn (18141886805318816727/512000000000000000) (3636328704074487011/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4212341/1048576) (4294027/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8307/2048) (40843/1048576) (by norm_num) hx13
  have hc13r : (-100156261/156250000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1157632129/2000000000) := cos_encl2 _ (8307/2048) (isub (-100156261/156250000) (-1157632129/2000000000) (imul_py (-1220278979/2000000000) (-3048383227/5000000000) pt125.1 hd13.1 (by norm_num)) (imul_nx (-308605809/10000000000) (308605809/10000000000) pt125.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8160595079/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1535854989/2000000000) := sin_encl2 _ (8307/2048) (iadd (-8160595079/10000000000) (-1535854989/2000000000) (imul_py (-7922940133/10000000000) (-7916929891/10000000000) pt125.2 hd13.1 (by norm_num)) (imul_nx (-118827473/5000000000) (118827473/5000000000) pt125.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-100156261/156250000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1157632129/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8160595079/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1535854989/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-34345699/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-953451689/10000000000) := imul_px (-34345699/312500000) (-953451689/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-55968811/400000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1264964489/10000000000) := imul_px (-55968811/400000000) (-1264964489/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-548367479/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (262259931/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1034385421/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2827961561/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2623301/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (683435/4194304) := rpow_mid 14 (by norm_num) rp129 rp130 h1 h2
  have hx14r : (233325656154526067/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4676739470246023363/128000000000000000) := imul_nn (233325656154526067/6400000000000000) (4676739470246023363/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5285873/1048576) (5369871/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5203/1024) (41999/1048576) (by norm_num) hx14
  have hc14r : (1613599517/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (497166569/1250000000) := cos_encl2 _ (5203/1024) (isub (1613599517/5000000000) (497166569/1250000000) (imul_nn (3600820459/10000000000) (3603711127/10000000000) pt128.1 hd14.1 (by norm_num)) (imul_nx (-14944857/400000000) (14944857/400000000) pt128.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2368107733/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4588133499/5000000000) := sin_encl2 _ (5203/1024) (iadd (-2368107733/2500000000) (-4588133499/5000000000) (imul_py (-1865618033/2000000000) (-1864121553/2000000000) pt128.2 hd14.1 (by norm_num)) (imul_px (-144340767/10000000000) (144340767/10000000000) pt128.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1613599517/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (497166569/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2368107733/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4588133499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (504607823/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (648080891/10000000000) := imul_nn (504607823/10000000000) (648080891/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1543472013/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-358702397/2500000000) := imul_px (-1543472013/10000000000) (-358702397/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-5469957/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (339424123/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3977239/78125000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1393151973/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-530350193/10000000000) (13674893/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-7048164663/10000000000) (19287808127/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (3532254761/5000000000) (4536566237/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-257002667/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (14187307747/5000000000) := iadd (-257002667/5000000000) (14187307747/5000000000) (iadd (-947314357/1250000000) (965074151/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-75730059/1250000000) (23496170859/10000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-54419999/1250000000) (3977239/250000000) hM hI14 (by norm_num)
  have f3 := icmul (-10804304091/5000000000) (-2510916779/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (96612021/50000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (45540139033/10000000000) := isub (96612021/50000000) (45540139033/10000000000) (isub (-47808127/625000000) (23931530851/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (45/64) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-202525279/10000000000) (-149805447/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-21368947977/10000000000) (-4955277449/2500000000) hT hi14 (by norm_num)
  have hY := iadd (-2696434157/1250000000) (-19970915243/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6970881117/10000000000) (8972502727/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (53244887/1250000000) (96467001/2000000000) hM hi14 (by norm_num)
  have hYI := isub (101383533/156250000) (8546543631/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-225/1024) (-209/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1918961801529/10000000000) (-1910432167053/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (25902099609/5000000000) (56244201661/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-124364247413/10000000000) (-1205023771/125000000) hw hr14 (by norm_num)
  have g2 := imul_px (-2170283779/2500000000) (-7432916173/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-133045382529/10000000000) (-103834817853/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1307040209/5000000000) (3645079233/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (274110639051/10000000000) (74046595867/2500000000) hw hi14 (by norm_num)
  have hZI := isub (-5871446061/200000000) (-135232779909/5000000000) g3 g4 (by norm_num)
  have hPR2 : (4339757743/5000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (38542287731/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13301678199/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (40685951931/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4339757743/5000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (13301678199/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (11/16) (45/64) (14177/1024) (683435/4194304) (4339757743/5000000000) (13301678199/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

end RB2_G4x_c58
end EM

#print axioms EM.RB2_G4x_c58.tile0
#print axioms EM.RB2_G4x_c58.tile1
#print axioms EM.RB2_G4x_c58.tile2
#print axioms EM.RB2_G4x_c58.tile3
#print axioms EM.RB2_G4x_c58.tile4
#print axioms EM.RB2_G4x_c58.tile5
