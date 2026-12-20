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
namespace RB2_G4x_c59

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

theorem pt0 : ((-987044743/1000000000) ≤ Real.cos (1691/512) ∧ Real.cos (1691/512) ≤ (-9870447429/10000000000)) ∧ ((-1604452411/10000000000) ≤ Real.sin (1691/512) ∧ Real.sin (1691/512) ≤ (-160445241/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (23/32) 46 64 (10194231/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (2576311/4194304) :=
  rpow_hi 2 (by norm_num) (45/64) 45 64 (2576311/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1740940421/2000000000) ≤ Real.cos (1345/512) ∧ Real.cos (1345/512) ≤ (-1088087763/1250000000)) ∧ ((4922211013/10000000000) ≤ Real.sin (1345/512) ∧ Real.sin (1345/512) ≤ (2461105507/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (23/32) 46 64 (3808543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (7748973/16777216) :=
  rpow_hi 3 (by norm_num) (45/64) 45 64 (7748973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((379408117/400000000) ≤ Real.cos (165/512) ∧ Real.cos (165/512) ≤ (4742601463/5000000000)) ∧ ((3167163629/10000000000) ≤ Real.sin (165/512) ∧ Real.sin (165/512) ≤ (316716363/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (23/32) 46 64 (6194255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (6329897/16777216) :=
  rpow_hi 4 (by norm_num) (45/64) 45 64 (6329897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-4823347261/5000000000) ≤ Real.cos (1745/512) ∧ Real.cos (1745/512) ≤ (-9646694521/10000000000)) ∧ ((-1317315909/5000000000) ≤ Real.sin (1745/512) ∧ Real.sin (1745/512) ≤ (-2634631817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (23/32) 46 64 (5276367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (2705371/8388608) :=
  rpow_hi 5 (by norm_num) (45/64) 45 64 (2705371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1172709473/1250000000) ≤ Real.cos (759/128) ∧ Real.cos (759/128) ≤ (1876335157/2000000000)) ∧ ((-1730907239/5000000000) ≤ Real.sin (759/128) ∧ Real.sin (759/128) ≤ (-3461814477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (23/32) 46 64 (4628321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (1189933/4194304) :=
  rpow_hi 6 (by norm_num) (45/64) 45 64 (1189933/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-16096691/78125000) ≤ Real.cos (1821/1024) ∧ Real.cos (1821/1024) ≤ (-2060376447/10000000000)) ∧ ((9785440659/10000000000) ≤ Real.sin (1821/1024) ∧ Real.sin (1821/1024) ≤ (489272033/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (23/32) 46 64 (4142909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (4270813/16777216) :=
  rpow_hi 7 (by norm_num) (45/64) 45 64 (4270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-8854163353/10000000000) ≤ Real.cos (29/8) ∧ Real.cos (29/8) ≤ (-1106770419/1250000000)) ∧ ((-4647987881/10000000000) ≤ Real.sin (29/8) ∧ Real.sin (29/8) ≤ (-116199697/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (23/32) 46 64 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (3888079/16777216) :=
  rpow_hi 8 (by norm_num) (45/64) 45 64 (3888079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((2577183873/5000000000) ≤ Real.cos (1345/256) ∧ Real.cos (1345/256) ≤ (5154367747/10000000000)) ∧ ((-1713855223/2000000000) ≤ Real.sin (1345/256) ∧ Real.sin (1345/256) ≤ (-4284638057/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (23/32) 46 64 (3458261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (223691/1048576) :=
  rpow_hi 9 (by norm_num) (45/64) 45 64 (223691/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1137384861/1250000000) ≤ Real.cos (219/512) ∧ Real.cos (219/512) ≤ (9099078889/10000000000)) ∧ ((4148103587/10000000000) ≤ Real.sin (219/512) ∧ Real.sin (219/512) ≤ (1037025897/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (23/32) 46 64 (3206045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (415437/2097152) :=
  rpow_hi 10 (by norm_num) (45/64) 45 64 (415437/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-348802021/2000000000) ≤ Real.cos (447/256) ∧ Real.cos (447/256) ≤ (-218001263/1250000000)) ∧ ((1969349423/2000000000) ≤ Real.sin (447/256) ∧ Real.sin (447/256) ≤ (2461686779/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (23/32) 46 64 (2993771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (388509/2097152) :=
  rpow_hi 11 (by norm_num) (45/64) 45 64 (388509/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4907765679/5000000000) ≤ Real.cos (755/256) ∧ Real.cos (755/256) ≤ (-9815531357/10000000000)) ∧ ((23898693/125000000) ≤ Real.sin (755/256) ∧ Real.sin (755/256) ≤ (1911895441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (23/32) 46 64 (703069/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (730905/4194304) :=
  rpow_hi 12 (by norm_num) (45/64) 45 64 (730905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-9844174017/10000000000) ≤ Real.cos (1699/512) ∧ Real.cos (1699/512) ≤ (-153815219/156250000)) ∧ ((-70339041/400000000) ≤ Real.sin (1699/512) ∧ Real.sin (1699/512) ≤ (-219809503/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (45/64) 45 64 (10305239/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 44 64 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-4412282579/5000000000) ≤ Real.cos (5431/2048) ∧ Real.cos (5431/2048) ≤ (-8824565157/10000000000)) ∧ ((2351969907/5000000000) ≤ Real.sin (5431/2048) ∧ Real.sin (5431/2048) ≤ (940787963/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (45/64) 45 64 (968621/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 44 64 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9379922561/10000000000) ≤ Real.cos (725/2048) ∧ Real.cos (725/2048) ≤ (4689961281/5000000000)) ∧ ((3466562091/10000000000) ≤ Real.sin (725/2048) ∧ Real.sin (725/2048) ≤ (866640523/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (45/64) 45 64 (1582473/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 44 64 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9543765097/10000000000) ≤ Real.cos (7055/2048) ∧ Real.cos (7055/2048) ≤ (-1192970637/1250000000)) ∧ ((-373257363/1250000000) ≤ Real.sin (7055/2048) ∧ Real.sin (7055/2048) ≤ (-2986058903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (45/64) 45 64 (5410737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 44 64 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((9514232041/10000000000) ≤ Real.cos (12227/2048) ∧ Real.cos (12227/2048) ≤ (4757116021/5000000000)) ∧ ((-615772317/2000000000) ≤ Real.sin (12227/2048) ∧ Real.sin (12227/2048) ≤ (-192428849/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (45/64) 45 64 (4759727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 44 64 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-2493002071/10000000000) ≤ Real.cos (3733/2048) ∧ Real.cos (3733/2048) ≤ (-249300207/1000000000)) ∧ ((4842131263/5000000000) ≤ Real.sin (3733/2048) ∧ Real.sin (3733/2048) ≤ (9684262527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (45/64) 45 64 (533851/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 44 64 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-2156043091/2500000000) ≤ Real.cos (7521/2048) ∧ Real.cos (7521/2048) ≤ (-8624172363/10000000000)) ∧ ((-5061980941/10000000000) ≤ Real.sin (7521/2048) ∧ Real.sin (7521/2048) ≤ (-253099047/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (45/64) 45 64 (1944037/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 44 64 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((5574590043/10000000000) ≤ Real.cos (5431/1024) ∧ Real.cos (5431/1024) ≤ (1393647511/2500000000)) ∧ ((-8302044679/10000000000) ≤ Real.sin (5431/1024) ∧ Real.sin (5431/1024) ≤ (-4151022339/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (45/64) 45 64 (3579051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 44 64 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((8870039417/10000000000) ≤ Real.cos (983/2048) ∧ Real.cos (983/2048) ≤ (4435019709/5000000000)) ∧ ((4617618513/10000000000) ≤ Real.sin (983/2048) ∧ Real.sin (983/2048) ≤ (2308809257/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (45/64) 45 64 (3323491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((10:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (1722623/8388608) :=
  rpow_hi 10 (by norm_num) (11/16) 44 64 (1722623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-2274873919/10000000000) ≤ Real.cos (3687/2048) ∧ Real.cos (3687/2048) ≤ (-1137436959/5000000000)) ∧ ((9737810259/10000000000) ≤ Real.sin (3687/2048) ∧ Real.sin (3687/2048) ≤ (486890513/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (45/64) 45 64 (3108067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((11:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3226731/16777216) :=
  rpow_hi 11 (by norm_num) (11/16) 44 64 (3226731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-9908023727/10000000000) ≤ Real.cos (1539/512) ∧ Real.cos (1539/512) ≤ (-4954011863/5000000000)) ∧ ((676584407/5000000000) ≤ Real.sin (1539/512) ∧ Real.sin (1539/512) ≤ (270633763/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (45/64) 45 64 (2923615/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((12:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3039367/16777216) :=
  rpow_hi 12 (by norm_num) (11/16) 44 64 (3039367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-392988661/400000000) ≤ Real.cos (3409/1024) ∧ Real.cos (3409/1024) ≤ (-2456179131/2500000000)) ∧ ((-116507531/625000000) ≤ Real.sin (3409/1024) ∧ Real.sin (3409/1024) ≤ (-372824099/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-139084973/156250000) ≤ Real.cos (5465/2048) ∧ Real.cos (5465/2048) ≤ (-8901438271/10000000000)) ∧ ((2278398379/5000000000) ≤ Real.sin (5465/2048) ∧ Real.sin (5465/2048) ≤ (4556796759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((9305076219/10000000000) ≤ Real.cos (3/8) ∧ Real.cos (3/8) ≤ (465253811/500000000)) ∧ ((366272529/1000000000) ≤ Real.sin (3/8) ∧ Real.sin (3/8) ≤ (3662725291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-2367006597/2500000000) ≤ Real.cos (7105/2048) ∧ Real.cos (7105/2048) ≤ (-9468026387/10000000000)) ∧ ((-643629593/2000000000) ≤ Real.sin (7105/2048) ∧ Real.sin (7105/2048) ≤ (-804536991/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((959485259/1000000000) ≤ Real.cos (12283/2048) ∧ Real.cos (12283/2048) ≤ (9594852591/10000000000)) ∧ ((-2817588289/10000000000) ≤ Real.sin (12283/2048) ∧ Real.sin (12283/2048) ≤ (-44024817/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-2775610311/10000000000) ≤ Real.cos (3793/2048) ∧ Real.cos (3793/2048) ≤ (-277561031/1000000000)) ∧ ((4803540033/5000000000) ≤ Real.sin (3793/2048) ∧ Real.sin (3793/2048) ≤ (9607080067/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-4230900263/5000000000) ≤ Real.cos (7585/2048) ∧ Real.cos (7585/2048) ≤ (-338472021/400000000)) ∧ ((-1065794199/2000000000) ≤ Real.sin (7585/2048) ∧ Real.sin (7585/2048) ≤ (-2664485497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((292356033/500000000) ≤ Real.cos (5465/1024) ∧ Real.cos (5465/1024) ≤ (5847120661/10000000000)) ∧ ((-2028102253/2500000000) ≤ Real.sin (5465/1024) ∧ Real.sin (5465/1024) ≤ (-8112409011/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((4351126877/5000000000) ≤ Real.cos (1055/2048) ∧ Real.cos (1055/2048) ≤ (1740450751/2000000000)) ∧ ((4926538297/10000000000) ≤ Real.sin (1055/2048) ∧ Real.sin (1055/2048) ≤ (2463269149/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-2629878227/10000000000) ≤ Real.cos (1881/1024) ∧ Real.cos (1881/1024) ≤ (-1314939113/5000000000)) ∧ ((9647991527/10000000000) ≤ Real.sin (1881/1024) ∧ Real.sin (1881/1024) ≤ (1205998941/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-9951885631/10000000000) ≤ Real.cos (6233/2048) ∧ Real.cos (6233/2048) ≤ (-995188563/1000000000)) ∧ ((489890903/5000000000) ≤ Real.sin (6233/2048) ∧ Real.sin (6233/2048) ≤ (979781807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-1229323391/1250000000) ≤ Real.cos (6807/2048) ∧ Real.cos (6807/2048) ≤ (-9834587127/10000000000)) ∧ ((-1811324387/10000000000) ≤ Real.sin (6807/2048) ∧ Real.sin (6807/2048) ≤ (-905662193/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-8863307067/10000000000) ≤ Real.cos (681/256) ∧ Real.cos (681/256) ≤ (-4431653533/5000000000)) ∧ ((2315263907/5000000000) ≤ Real.sin (681/256) ∧ Real.sin (681/256) ≤ (926105563/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((9343884271/10000000000) ≤ Real.cos (373/1024) ∧ Real.cos (373/1024) ≤ (583992767/625000000)) ∧ ((890639753/2500000000) ≤ Real.sin (373/1024) ∧ Real.sin (373/1024) ≤ (3562559013/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-9506604031/10000000000) ≤ Real.cos (885/256) ∧ Real.cos (885/256) ≤ (-950660403/1000000000)) ∧ ((-3102334573/10000000000) ≤ Real.sin (885/256) ∧ Real.sin (885/256) ≤ (-775583643/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((9555435353/10000000000) ≤ Real.cos (12255/2048) ∧ Real.cos (12255/2048) ≤ (4777717677/5000000000)) ∧ ((-5897001/20000000) ≤ Real.sin (12255/2048) ∧ Real.sin (12255/2048) ≤ (-2948500499/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-2634588847/10000000000) ≤ Real.cos (3763/2048) ∧ Real.cos (3763/2048) ≤ (-1317294423/5000000000)) ∧ ((9646706257/10000000000) ≤ Real.sin (3763/2048) ∧ Real.sin (3763/2048) ≤ (4823353129/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-2136007349/2500000000) ≤ Real.cos (7553/2048) ∧ Real.cos (7553/2048) ≤ (-1708805879/2000000000)) ∧ ((-2598055123/5000000000) ≤ Real.sin (7553/2048) ∧ Real.sin (7553/2048) ≤ (-1039222049/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((89244413/156250000) ≤ Real.cos (681/128) ∧ Real.cos (681/128) ≤ (5711642433/10000000000)) ∧ ((-410417899/500000000) ≤ Real.sin (681/128) ∧ Real.sin (681/128) ≤ (-8208357979/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((4393752089/5000000000) ≤ Real.cos (1019/2048) ∧ Real.cos (1019/2048) ≤ (8787504179/10000000000)) ∧ ((4772815763/10000000000) ≤ Real.sin (1019/2048) ∧ Real.sin (1019/2048) ≤ (1193203941/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-2450420341/10000000000) ≤ Real.cos (931/512) ∧ Real.cos (931/512) ≤ (-122521017/500000000)) ∧ ((1939024911/2000000000) ≤ Real.sin (931/512) ∧ Real.sin (931/512) ≤ (2423781139/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-993142441/1000000000) ≤ Real.cos (3097/1024) ∧ Real.cos (3097/1024) ≤ (-9931424409/10000000000)) ∧ ((1169106153/10000000000) ≤ Real.sin (3097/1024) ∧ Real.sin (3097/1024) ≤ (584553077/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-5468522837/10000000000) ≤ Real.cos (4233/1024) ∧ Real.cos (4233/1024) ≤ (-1367130709/2500000000)) ∧ ((-2093072771/2500000000) ≤ Real.sin (4233/1024) ∧ Real.sin (4233/1024) ≤ (-8372291083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (1327525/8388608) ≤ (((13:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (23/32) 46 64 (1327525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((13:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (2763623/16777216) :=
  rpow_hi 13 (by norm_num) (45/64) 45 64 (2763623/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((271146299/625000000) ≤ Real.cos (5285/1024) ∧ Real.cos (5285/1024) ≤ (867668157/2000000000)) ∧ ((-1126240977/1250000000) ≤ Real.sin (5285/1024) ∧ Real.sin (5285/1024) ≤ (-1801985563/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp92 : (2517329/16777216) ≤ (((14:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (23/32) 46 64 (2517329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((14:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (1311653/8388608) :=
  rpow_hi 14 (by norm_num) (45/64) 45 64 (1311653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (10084419/16777216) ≤ (((2:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (47/64) 47 64 (10084419/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((2:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2548559/4194304) :=
  rpow_hi 2 (by norm_num) (23/32) 46 64 (2548559/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (935931/2097152) ≤ (((3:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (47/64) 47 64 (935931/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((3:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (7617091/16777216) :=
  rpow_hi 3 (by norm_num) (23/32) 46 64 (7617091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (6061525/16777216) ≤ (((4:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (47/64) 47 64 (6061525/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((4:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1548565/4194304) :=
  rpow_hi 4 (by norm_num) (23/32) 46 64 (1548565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (2572667/8388608) ≤ (((5:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (47/64) 47 64 (2572667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((5:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1319093/4194304) :=
  rpow_hi 5 (by norm_num) (23/32) 46 64 (1319093/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (2250271/8388608) ≤ (((6:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (47/64) 47 64 (2250271/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((6:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2314163/8388608) :=
  rpow_hi 6 (by norm_num) (23/32) 46 64 (2314163/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (502355/2097152) ≤ (((7:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (47/64) 47 64 (502355/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((7:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2071457/8388608) :=
  rpow_hi 7 (by norm_num) (23/32) 46 64 (2071457/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (3643451/16777216) ≤ (((8:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (47/64) 47 64 (3643451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((8:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 8 (by norm_num) (23/32) 46 64 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (835387/4194304) ≤ (((9:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (47/64) 47 64 (835387/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((9:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1729133/8388608) :=
  rpow_hi 9 (by norm_num) (23/32) 46 64 (1729133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (773187/4194304) ≤ (((10:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (47/64) 47 64 (773187/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((10:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1603025/8388608) :=
  rpow_hi 10 (by norm_num) (23/32) 46 64 (1603025/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (1441839/8388608) ≤ (((11:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (47/64) 47 64 (1441839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((11:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (187111/1048576) :=
  rpow_hi 11 (by norm_num) (23/32) 46 64 (187111/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 48 64 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((2:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (1260553/2097152) :=
  rpow_hi 2 (by norm_num) (47/64) 47 64 (1260553/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 48 64 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((3:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (7487453/16777216) :=
  rpow_hi 3 (by norm_num) (47/64) 47 64 (7487453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 48 64 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((4:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (3030765/8388608) :=
  rpow_hi 4 (by norm_num) (47/64) 47 64 (3030765/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 48 64 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((5:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (5145339/16777216) :=
  rpow_hi 5 (by norm_num) (47/64) 47 64 (5145339/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 48 64 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((6:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (4500547/16777216) :=
  rpow_hi 6 (by norm_num) (47/64) 47 64 (4500547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 48 64 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((7:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (4018845/16777216) :=
  rpow_hi 7 (by norm_num) (47/64) 47 64 (4018845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 48 64 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((8:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (56929/262144) :=
  rpow_hi 8 (by norm_num) (47/64) 47 64 (56929/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 48 64 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((9:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (3341553/16777216) :=
  rpow_hi 9 (by norm_num) (47/64) 47 64 (3341553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 48 64 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((10:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (3092753/16777216) :=
  rpow_hi 10 (by norm_num) (47/64) 47 64 (3092753/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (45/64) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (7073/512) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7073/512) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-19/64) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2576311/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2451315004046953011/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (2451315004046953011/256000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1726071/524288) (1737097/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1691/512) (5513/524288) (by norm_num) hx2
  have hc2r : (-9887318589/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9853030583/10000000000) := cos_encl2 _ (1691/512) (isub (-9887318589/10000000000) (-9853030583/10000000000) (imul_py (-987044743/1000000000) (-4934950871/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-16871159/10000000000) (16871159/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1708242269/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-30011477/200000000) := sin_encl2 _ (1691/512) (iadd (-1708242269/10000000000) (-30011477/200000000) (imul_py (-1604452411/10000000000) (-401090927/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-51894929/5000000000) (51894929/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9887318589/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9853030583/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1708242269/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-30011477/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1518297651/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5986933101/10000000000) := imul_px (-1518297651/2500000000) (-5986933101/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1049271429/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-911783961/10000000000) := imul_px (-1049271429/10000000000) (-911783961/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (981702349/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4013066899/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1049271429/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-911783961/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7748973/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3885242358871474997/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (3885242358871474997/256000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (684271/262144) (693009/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (1345/512) (4369/262144) (by norm_num) hx3
  have hc3r : (-1098342213/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1724291511/2000000000) := cos_encl2 _ (1345/512) (isub (-1098342213/1250000000) (-1724291511/2000000000) (imul_py (-1740940421/2000000000) (-4351746577/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-82035599/10000000000) (82035599/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2388225619/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5067287169/10000000000) := sin_encl2 _ (1345/512) (iadd (2388225619/5000000000) (5067287169/10000000000) (imul_nn (4921527393/10000000000) (2461105507/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-29015231/2000000000) (29015231/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1098342213/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1724291511/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2388225619/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5067287169/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4058372571/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3914259889/10000000000) := imul_px (-4058372571/10000000000) (-3914259889/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (542143581/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1170226081/5000000000) := imul_nn (542143581/2500000000) (1170226081/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-5262527/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9880701/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (223860579/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1428668201/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6329897/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4902630008097194967/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (4902630008097194967/256000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (39481/131072) (44999/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (165/512) (2759/131072) (by norm_num) hx4
  have hc4r : (2354108589/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1193983767/1250000000) := cos_encl2 _ (165/512) (isub (2354108589/2500000000) (1193983767/1250000000) (imul_nn (4741550783/5000000000) (4742601463/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6666721/1000000000) (6666721/1000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1483401599/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (673364481/2000000000) := sin_encl2 _ (165/512) (iadd (1483401599/5000000000) (673364481/2000000000) (imul_nn (3166461973/10000000000) (316716363/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-7986351/400000000) (7986351/400000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2354108589/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1193983767/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1483401599/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (673364481/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (217287971/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (180191857/500000000) := imul_nn (217287971/625000000) (180191857/500000000) hp4 hc4 (by norm_num)
  have hi4 : (273840659/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (50810907/400000000) := imul_nn (273840659/2500000000) (50810907/400000000) hp4 hs4 (by norm_num)
  have hS4 : (3345044361/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (74052883/200000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2214665531/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (674735219/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2705371/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11383554354639790191/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (11383554354639790191/512000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1774049/524288) (1799711/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1745/512) (12831/524288) (by norm_num) hx5
  have hc5r : (-606948273/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9579327793/10000000000) := cos_encl2 _ (1745/512) (isub (-606948273/625000000) (-9579327793/10000000000) (imul_py (-4823347261/5000000000) (-9643805639/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-32238923/5000000000) (32238923/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2870717209/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-599439359/2500000000) := sin_encl2 _ (1745/512) (iadd (-2870717209/10000000000) (-599439359/2500000000) (imul_py (-1317315909/5000000000) (-2633842827/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-236085391/10000000000) (236085391/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-606948273/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9579327793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2870717209/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-599439359/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3131905091/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3012660089/10000000000) := imul_px (-3131905091/10000000000) (-3012660089/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-925821673/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-188521269/2500000000) := imul_px (-925821673/10000000000) (-188521269/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (21313927/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (689984061/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (644421929/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9724279/50000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1189933/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12673114725843426833/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (12673114725843426833/512000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6189227/1048576) (6246229/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (759/128) (28501/1048576) (by norm_num) hx6
  have hc6r : (9284115801/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2368942557/2500000000) := cos_encl2 _ (759/128) (isub (9284115801/10000000000) (2368942557/2500000000) (imul_nn (2344552561/2500000000) (1876335157/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-94094443/10000000000) (94094443/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-464601841/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3205535451/10000000000) := sin_encl2 _ (759/128) (iadd (-464601841/1250000000) (-3205535451/10000000000) (imul_py (-1730907239/5000000000) (-3460535701/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-1020001/40000000) (1020001/40000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9284115801/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2368942557/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-464601841/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3205535451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (102448149/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1344148123/5000000000) := imul_nn (102448149/400000000) (1344148123/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-42178731/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-442154617/5000000000) := imul_px (-42178731/400000000) (-442154617/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (554868599/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3378280307/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (234375583/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (530273283/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4270813/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13763422484261622667/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (13763422484261622667/512000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1833731/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1821/1024) (30973/1048576) (by norm_num) hx7
  have hc7r : (-587355077/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354086749/2000000000) := cos_encl2 _ (1821/1024) (isub (-587355077/2500000000) (-354086749/2000000000) (imul_py (-16096691/78125000) (-411895521/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-14452193/500000000) (14452193/500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2430078007/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9846300379/10000000000) := sin_encl2 _ (1821/1024) (iadd (2430078007/2500000000) (9846300379/10000000000) (imul_nn (9781171747/10000000000) (489272033/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-60859719/10000000000) (60859719/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-587355077/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-354086749/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2430078007/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9846300379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-934483/15625000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-437184923/10000000000) := imul_px (-934483/15625000) (-437184923/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (240030099/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1253238549/5000000000) := imul_nn (240030099/1000000000) (1253238549/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (17410191/80000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (367636923/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2634676573/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (222938979/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14707890024294866773/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (14707890024294866773/512000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3767991/1048576) (3834185/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (29/8) (33097/1048576) (by norm_num) hx8
  have hc8r : (-4500435661/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-870304481/1000000000) := cos_encl2 _ (29/8) (isub (-4500435661/5000000000) (-870304481/1000000000) (imul_py (-8854163353/10000000000) (-8849752779/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-146707969/10000000000) (146707969/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2463729279/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6985923/16000000) := sin_encl2 _ (29/8) (iadd (-2463729279/5000000000) (-6985923/16000000) (imul_py (-4647987881/10000000000) (-580709069/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-279470677/10000000000) (279470677/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4500435661/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-870304481/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2463729279/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6985923/16000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-521482509/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1952427773/10000000000) := imul_px (-521482509/2500000000) (-1952427773/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-142740817/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-61219191/625000000) := imul_px (-142740817/1250000000) (-61219191/625000000) hp8 hs8 (by norm_num)
  have hS8 : (90343839/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (988667611/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1492750037/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (40429947/156250000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (223691/1048576) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3885242358873115933/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (3885242358873115933/128000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5474169/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1345/256) (34951/1048576) (by norm_num) hx9
  have hc9r : (1216468613/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2719998877/5000000000) := cos_encl2 _ (1345/256) (isub (1216468613/2500000000) (2719998877/5000000000) (imul_nn (5151504459/10000000000) (5154367747/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-285630007/10000000000) (285630007/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2185270209/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8392711101/10000000000) := sin_encl2 _ (1345/256) (iadd (-2185270209/2500000000) (-8392711101/10000000000) (imul_py (-1713855223/2000000000) (-4282257911/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-171804721/10000000000) (171804721/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1216468613/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2719998877/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2185270209/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8392711101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (200599001/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (72531613/625000000) := imul_nn (200599001/2000000000) (72531613/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-1864720453/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-345995253/2000000000) := imul_px (-1864720453/10000000000) (-345995253/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (273334711/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2149173419/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-23248151/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (857540343/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (415437/2097152) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1628618436274026703/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (1628618436274026703/51200000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (102951/262144) (121305/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (219/512) (9177/262144) (by norm_num) hx10
  have hc10r : (8948288679/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (924429353/1000000000) := cos_encl2 _ (219/512) (isub (8948288679/10000000000) (924429353/1000000000) (imul_nn (227337583/250000000) (9099078889/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-145214641/10000000000) (145214641/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3827025993/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2233319691/5000000000) := sin_encl2 _ (219/512) (iadd (3827025993/10000000000) (2233319691/5000000000) (imul_nn (4145561787/10000000000) (1037025897/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-159267897/5000000000) (159267897/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8948288679/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (924429353/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3827025993/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2233319691/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (213746847/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1831255709/10000000000) := imul_nn (213746847/1250000000) (1831255709/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (146265239/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (176964499/2000000000) := imul_nn (146265239/2000000000) (176964499/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (140165681/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (497553641/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (359355779/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (871181419/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (388509/2097152) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (8480156632248125341/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33994961282475151551/1024000000000000000) := imul_nn (8480156632248125341/256000000000000000) (33994961282475151551/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1792731/1048576) (1869093/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (447/256) (38181/1048576) (by norm_num) hx11
  have hc11r : (-262819027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-346077961/2500000000) := cos_encl2 _ (447/256) (isub (-262819027/1250000000) (-346077961/2500000000) (imul_py (-348802021/2000000000) (-348570791/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-358542111/10000000000) (358542111/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9776716141/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9910250429/10000000000) := sin_encl2 _ (447/256) (iadd (9776716141/10000000000) (9910250429/10000000000) (imul_nn (4920109727/5000000000) (2461686779/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-63503313/10000000000) (63503313/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-262819027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-346077961/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9776716141/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9910250429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-19475471/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-247020283/10000000000) := imul_px (-19475471/500000000) (-247020283/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (436145801/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1835928671/10000000000) := imul_nn (436145801/2500000000) (1835928671/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (12069021/50000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (746681769/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2103938983/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3578291509/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (730905/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (17575744733943896599/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35228521574057136061/1024000000000000000) := imul_nn (17575744733943896599/512000000000000000) (35228521574057136061/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3052933/1048576) (3132027/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (755/256) (39547/1048576) (by norm_num) hx12
  have hc12r : (-1977527683/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1947288681/2000000000) := cos_encl2 _ (755/256) (isub (-1977527683/2000000000) (-1947288681/2000000000) (imul_py (-4907765679/5000000000) (-4904275231/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-72107057/10000000000) (72107057/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1540343327/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (570521949/2500000000) := sin_encl2 _ (755/256) (iadd (1540343327/10000000000) (570521949/2500000000) (imul_nn (955267841/5000000000) (1911895441/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-74038471/2000000000) (74038471/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1977527683/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1947288681/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1540343327/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (570521949/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1723033037/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1632068521/10000000000) := imul_px (-1723033037/10000000000) (-1632068521/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (129099803/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (397679659/10000000000) := imul_nn (129099803/5000000000) (397679659/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (690771163/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (525335081/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2362138589/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (124249099/312500000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-623835409/10000000000) (-194279389/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (8157913203/2500000000) (27523116821/5000000000) hT hI12 (by norm_num)
  have e3 := icmul (-5169099111/2500000000) (-4896205563/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (11331420959/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (35267132001/10000000000) := iadd (11331420959/10000000000) (35267132001/10000000000) (iadd (32007817403/10000000000) (54851954253/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9542625851/10000000000) (29092482201/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-1180366441/10000000000) (-332175739/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (387299409/1250000000) (1193038977/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (5434821421/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (2717445337/1000000000) := isub (5434821421/10000000000) (2717445337/1000000000) (isub (10206977329/10000000000) (15136424321/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (45/64) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (13/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (459019271/10000000000) (511525433/10000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (3566886353/10000000000) (5505766139/10000000000) hT hi12 (by norm_num)
  have hY := iadd (503238203/1250000000) (1504322893/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2981865157/1250000000) (-70456669/31250000) hT hr12 (by norm_num)
  have v2 := imul_py (-118061149/10000000000) (-72618639/10000000000) hM hi12 (by norm_num)
  have hYI := isub (-23782302617/10000000000) (-22428072931/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2133789063/10000000000) (-988769531/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1918898324967/10000000000) (-191036869049/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2806060791/500000000) (60570678711/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (12471410413/400000000) (330632520857/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (1449047581/10000000000) (1204386343/5000000000) hwi hi12 (by norm_num)
  have hZ := iadd (156617153953/5000000000) (333041293543/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-208730561/200000000) (-915936697/1000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-76310683153/10000000000) (-49325644319/10000000000) hw hi12 (by norm_num)
  have hZI := isub (38889116269/10000000000) (67151316183/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5249006711/5000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (711339319/200000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (16918921193/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (2470745829/625000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5249006711/5000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (16918921193/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (45/64) (23/32) (14177/1024) (730905/4194304) (5249006711/5000000000) (16918921193/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (45/64)) (h3 : (14177/1024) ≤ t) (h4 : t ≤ (28385/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14177/1024) ≤ t ∧ t ≤ (28385/2048) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-19/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2r : (4913373789392570739/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1967498272021927309/204800000000000000) := imul_nn (4913373789392570739/512000000000000000) (1967498272021927309/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (868477/262144) (871299/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1699/512) (1411/262144) (by norm_num) hx2
  have hc2r : (-9853639081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-196691327/200000000) := cos_encl2 _ (1699/512) (isub (-9853639081/10000000000) (-196691327/200000000) (imul_py (-9844174017/10000000000) (-4922015707/5000000000) pt33.1 hd2.1 (by norm_num)) (imul_nx (-1183133/1250000000) (1183133/1250000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-362292533/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170546391/1000000000) := sin_encl2 _ (1699/512) (iadd (-362292533/2000000000) (-170546391/1000000000) (imul_py (-70339041/400000000) (-35169011/200000000) pt33.2 hd2.1 (by norm_num)) (imul_nx (-662333/125000000) (662333/125000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9853639081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-196691327/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-362292533/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-170546391/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1529602719/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1208157023/2000000000) := imul_px (-1529602719/2500000000) (-1208157023/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-224957963/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1047564339/10000000000) := imul_px (-224957963/2000000000) (-1047564339/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (970397281/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (791842977/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-224957963/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1047564339/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3r : (7787513208217291253/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6236821962773907323/409600000000000000) := imul_nn (7787513208217291253/512000000000000000) (6236821962773907323/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2771871/1048576) (2789473/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5431/2048) (8801/1048576) (by norm_num) hx3
  have hc3r : (-4432023339/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8784772803/10000000000) := cos_encl2 _ (5431/2048) (isub (-4432023339/5000000000) (-8784772803/10000000000) (imul_py (-4412282579/5000000000) (-8824254323/10000000000) pt36.1 hd3.1 (by norm_num)) (imul_px (-493519/125000000) (493519/125000000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (462970701/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778006929/10000000000) := sin_encl2 _ (5431/2048) (iadd (462970701/1000000000) (4778006929/10000000000) (imul_nn (1175943531/2500000000) (940787963/2000000000) pt36.2 hd3.1 (by norm_num)) (imul_nx (-37033557/5000000000) (37033557/5000000000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4432023339/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8784772803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (462970701/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4778006929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-104124117/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2028731207/5000000000) := imul_px (-104124117/250000000) (-2028731207/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2138343541/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1122525119/5000000000) := imul_nn (2138343541/10000000000) (1122525119/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-70843889/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-98247529/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (506776863/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1197485899/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4r : (9826747578791733783/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (393499654404133403/20480000000000000) := imul_nn (9826747578791733783/512000000000000000) (393499654404133403/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (22499/65536) (23901/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (725/2048) (701/65536) (by norm_num) hx4
  have hc4r : (9342306193/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (294281323/312500000) := cos_encl2 _ (725/2048) (isub (9342306193/10000000000) (294281323/312500000) (imul_nn (9379385967/10000000000) (4689961281/5000000000) pt39.1 hd4.1 (by norm_num)) (imul_px (-18539887/5000000000) (18539887/5000000000) pt39.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3366032271/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3566893601/10000000000) := sin_encl2 _ (725/2048) (iadd (3366032271/10000000000) (3566893601/10000000000) (imul_nn (173318189/500000000) (866640523/2500000000) pt39.2 hd4.1 (by norm_num)) (imul_px (-100331509/10000000000) (100331509/10000000000) pt39.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9342306193/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (294281323/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3366032271/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3566893601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (352476771/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1815376201/5000000000) := imul_nn (352476771/1000000000) (1815376201/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (31749339/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (5371977/39062500) := imul_nn (31749339/250000000) (5371977/39062500) hp4 hs4 (by norm_num)
  have hS4 : (1620696077/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3532504873/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1141763643/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2572712011/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp43 rp44 h1 h2
  have hx5r : (22817001284565008559/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913677902889343823/40960000000000000) := imul_nn (22817001284565008559/1024000000000000000) (913677902889343823/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3599353/1048576) (3624967/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7055/2048) (12807/1048576) (by norm_num) hx5
  have hc5r : (-4790117973/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9506582403/10000000000) := cos_encl2 _ (7055/2048) (isub (-4790117973/5000000000) (-9506582403/10000000000) (imul_py (-9543765097/10000000000) (-2385763313/2500000000) pt42.1 hd5.1 (by norm_num)) (imul_nx (-36470849/10000000000) (36470849/10000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-620524731/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2869271429/10000000000) := sin_encl2 _ (7055/2048) (iadd (-620524731/2000000000) (-2869271429/10000000000) (imul_py (-373257363/1250000000) (-149291809/500000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-116564751/10000000000) (116564751/10000000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4790117973/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9506582403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-620524731/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2869271429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1584180143/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1532960449/5000000000) := imul_px (-1584180143/5000000000) (-1532960449/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-513047363/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-185070909/2000000000) := imul_px (-513047363/5000000000) (-185070909/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (18257967/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18663359/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (15717907/125000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (823678733/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp46 rp47 h1 h2
  have hx6r : (25401773995232894417/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2034363701362544153/81920000000000000) := imul_nn (25401773995232894417/1024000000000000000) (2034363701362544153/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1561445/262144) (1568667/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12227/2048) (3611/262144) (by norm_num) hx6
  have hc6r : (2367729617/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778321483/5000000000) := cos_encl2 _ (12227/2048) (isub (2367729617/2500000000) (4778321483/5000000000) (imul_nn (594583087/625000000) (4757116021/5000000000) pt45.1 hd6.1 (by norm_num)) (imul_nx (-10602731/2500000000) (10602731/2500000000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-50154983/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1473756077/5000000000) := sin_encl2 _ (12227/2048) (iadd (-50154983/156250000) (-1473756077/5000000000) (imul_py (-615772317/2000000000) (-3078569481/10000000000) pt45.2 hd6.1 (by norm_num)) (imul_px (-131057327/10000000000) (131057327/10000000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2367729617/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4778321483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-50154983/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1473756077/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (335864621/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (697054341/2500000000) := imul_nn (335864621/1250000000) (697054341/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-936516273/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-209053653/2500000000) := imul_px (-936516273/10000000000) (-209053653/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (689987209/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3254801339/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (320916287/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (405571427/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7r : (27587168183143931083/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2761732979048017527/102400000000000000) := imul_nn (27587168183143931083/1024000000000000000) (2761732979048017527/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (473917/262144) (481731/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3733/2048) (3907/262144) (by norm_num) hx7
  have hc7r : (-527467307/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7338721/31250000) := cos_encl2 _ (3733/2048) (isub (-527467307/2000000000) (-7338721/31250000) (imul_py (-2493002071/10000000000) (-38948831/156250000) pt48.1 hd7.1 (by norm_num)) (imul_px (-1127613/78125000) (1127613/78125000) pt48.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (602876949/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860709143/5000000000) := sin_encl2 _ (3733/2048) (iadd (602876949/625000000) (4860709143/5000000000) (imul_nn (9683186943/10000000000) (9684262527/10000000000) pt48.2 hd7.1 (by norm_num)) (imul_nx (-37155759/10000000000) (37155759/10000000000) pt48.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-527467307/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-7338721/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (602876949/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4860709143/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-138417467/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-298903163/5000000000) := imul_px (-138417467/2000000000) (-298903163/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2455493637/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2551085303/10000000000) := imul_nn (2455493637/10000000000) (2551085303/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2067861501/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2656995013/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (694102481/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3362228157/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp52 rp53 h1 h2
  have hx8r : (29480242736381779477/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11804989632121487179/409600000000000000) := imul_nn (29480242736381779477/1024000000000000000) (11804989632121487179/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (59909/16384) (60427/16384) hx8r (by norm_num)
  have hd8 := dtrig _ (7521/2048) (259/16384) (by norm_num) hx8
  have hc8r : (-8704192693/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-427153723/500000000) := cos_encl2 _ (7521/2048) (isub (-8704192693/10000000000) (-427153723/500000000) (imul_py (-2156043091/2500000000) (-8623094789/10000000000) pt51.1 hd8.1 (by norm_num)) (imul_nx (-80020329/10000000000) (80020329/10000000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-81223637/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1231254157/2500000000) := sin_encl2 _ (7521/2048) (iadd (-81223637/156250000) (-1231254157/2500000000) (imul_py (-5061980941/10000000000) (-1012269691/2000000000) pt51.2 hd8.1 (by norm_num)) (imul_nx (-136331827/10000000000) (136331827/10000000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8704192693/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-427153723/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-81223637/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1231254157/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1041896143/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-98991709/500000000) := imul_px (-1041896143/5000000000) (-98991709/500000000) hp8 hc8 (by norm_num)
  have hi8 : (-622240593/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-285339789/2500000000) := imul_px (-622240593/5000000000) (-285339789/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-3186157/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (677160833/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (765964369/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2220869001/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp55 rp56 h1 h2
  have hx9r : (7787513208220580317/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12473643925542779147/409600000000000000) := imul_nn (7787513208220580317/256000000000000000) (12473643925542779147/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5543743/1048576) (5578945/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5431/1024) (17601/1048576) (by norm_num) hx9
  have hc9r : (5434449721/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (228557801/400000000) := cos_encl2 _ (5431/1024) (isub (5434449721/10000000000) (228557801/400000000) (imul_nn (2786902351/5000000000) (1393647511/2500000000) pt54.1 hd9.1 (by norm_num)) (imul_nx (-139354981/10000000000) (139354981/10000000000) pt54.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8395617639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4103651069/5000000000) := sin_encl2 _ (5431/1024) (iadd (-8395617639/10000000000) (-4103651069/5000000000) (imul_py (-8302044679/10000000000) (-4150437549/5000000000) pt54.2 hd9.1 (by norm_num)) (imul_px (-584831/62500000) (584831/62500000) pt54.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5434449721/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (228557801/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8395617639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4103651069/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (231864127/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1261521463/10000000000) := imul_nn (231864127/2000000000) (1261521463/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-370715917/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1750847871/10000000000) := imul_px (-370715917/2000000000) (-1750847871/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (22867797/200000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (242335287/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-321650847/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (47002113/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp58 rp59 h1 h2
  have hx10r : (3264374886336332047/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6535887786466131513/204800000000000000) := imul_nn (3264374886336332047/102400000000000000) (6535887786466131513/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (242413/524288) (260883/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (983/2048) (9235/524288) (by norm_num) hx10
  have hc10r : (2196831741/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790275167/2000000000) := cos_encl2 _ (983/2048) (isub (2196831741/2500000000) (1790275167/2000000000) (imul_nn (8868663381/10000000000) (4435019709/5000000000) pt57.1 hd10.1 (by norm_num)) (imul_px (-81336417/10000000000) (81336417/10000000000) pt57.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4460662059/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4773858623/10000000000) := sin_encl2 _ (983/2048) (iadd (4460662059/10000000000) (4773858623/10000000000) (imul_nn (577112771/1250000000) (2308809257/5000000000) pt57.2 hd10.1 (by norm_num)) (imul_px (-156240109/10000000000) (156240109/10000000000) pt57.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2196831741/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1790275167/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4460662059/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4773858623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (435182483/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (14705511/80000000) := imul_nn (435182483/2500000000) (14705511/80000000) hp10 hc10 (by norm_num)
  have hi10 : (883637083/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (490162293/5000000000) := imul_nn (883637083/10000000000) (490162293/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1442059891/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3776871171/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (140496559/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (362586429/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp61 rp62 h1 h2
  have hx11r : (16997480641224610909/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13612851463681416051/409600000000000000) := imul_nn (16997480641224610909/512000000000000000) (13612851463681416051/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1868567/1048576) (1906921/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3687/2048) (19177/1048576) (by norm_num) hx11
  have hc11r : (-2452964957/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2096402437/10000000000) := cos_encl2 _ (3687/2048) (isub (-2452964957/10000000000) (-2096402437/10000000000) (imul_py (-2274873919/10000000000) (-90979739/400000000) pt60.1 hd11.1 (by norm_num)) (imul_px (-89045519/5000000000) (89045519/5000000000) pt60.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2423644363/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2444853637/2500000000) := sin_encl2 _ (3687/2048) (iadd (2423644363/2500000000) (2444853637/2500000000) (imul_nn (486809087/500000000) (486890513/500000000) pt60.2 hd11.1 (by norm_num)) (imul_nx (-650067/156250000) (650067/156250000) pt60.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2452964957/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2096402437/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2423644363/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2444853637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-18870969/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-194184757/5000000000) := imul_px (-18870969/400000000) (-194184757/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (179597117/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (940428379/5000000000) := imul_nn (179597117/1000000000) (940428379/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2412345557/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3388501657/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1178978703/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1665601237/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp64 rp65 h1 h2
  have hx12r : (35228521574031192151/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14106815050851545561/409600000000000000) := imul_nn (35228521574031192151/1024000000000000000) (14106815050851545561/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3132015/1048576) (3171729/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1539/512) (19857/1048576) (by norm_num) hx12
  have hc12r : (-1986729767/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9880622039/10000000000) := cos_encl2 _ (1539/512) (isub (-1986729767/2000000000) (-9880622039/10000000000) (imul_py (-9908023727/10000000000) (-9906247147/10000000000) pt63.1 hd12.1 (by norm_num)) (imul_px (-6406277/2500000000) (6406277/2500000000) pt63.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (291324209/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (19259977/125000000) := sin_encl2 _ (1539/512) (iadd (291324209/2500000000) (19259977/125000000) (imul_nn (1352926181/10000000000) (270633763/2000000000) pt63.2 hd12.1 (by norm_num)) (imul_nx (-37525869/2000000000) (37525869/2000000000) pt63.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1986729767/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9880622039/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (291324209/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (19259977/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1799583701/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-107612963/625000000) := imul_px (-1799583701/10000000000) (-107612963/625000000) hp12 hc12 (by norm_num)
  have hi12 : (203065831/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (279131597/10000000000) := imul_nn (203065831/10000000000) (279131597/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (2393601/39062500) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1666694249/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2561023237/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3610334071/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-520841953/10000000000) (-45478419/2500000000) hM hS12 (by norm_num)
  have e2 := imul_nn (8864166609/2500000000) (3127421039/625000000) hT hI12 (by norm_num)
  have e3 := icmul (-5398751103/2500000000) (-322838889/156250000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (13340820071/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (7298783513/2500000000) := iadd (13340820071/10000000000) (7298783513/2500000000) (iadd (34935824483/10000000000) (12464205737/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1060440043/1250000000) (23100154423/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-564114699/5000000000) (-760303773/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (609197493/2500000000) (837394791/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (5894244953/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (21791593849/10000000000) := isub (5894244953/10000000000) (21791593849/10000000000) (isub (9243824117/10000000000) (24228383821/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (45/64) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (255580787/5000000000) (562369907/10000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (351423863/1250000000) (967181443/2500000000) hT hi12 (by norm_num)
  have hY := iadd (1661276239/5000000000) (4431095679/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1247099203/500000000) (-23837952757/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-697829/80000000) (-3767823/625000000) hM hi12 (by norm_num)
  have hYI := isub (-6220424723/2500000000) (-5937681033/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-225/1024) (-209/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-15385242939/80000000) (-239850693941/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (51917724609/10000000000) (56305694581/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (330381361313/10000000000) (173043952681/5000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (1054271589/10000000000) (314333969/2000000000) hwi hi12 (by norm_num)
  have hZ := iadd (165717816451/5000000000) (347659575207/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-405307241/400000000) (-8939232283/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-26840671449/5000000000) (-304409253/78125000) hw hi12 (by norm_num)
  have hZI := isub (28831703359/10000000000) (8948422123/2000000000) g3 g4 (by norm_num)
  have hPR2 : (1342690857/1000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (29948160419/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (17969827181/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (34543152397/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1342690857/1000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (17969827181/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (11/16) (45/64) (28385/2048) (3039367/16777216) (1342690857/1000000000) (17969827181/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (45/64)) (h3 : (28385/2048) ≤ t) (h4 : t ≤ (111/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28385/2048) ≤ t ∧ t ≤ (111/8) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-19/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2r : (1967498272016761239/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (38469668521126287/4000000000000000) := imul_nn (1967498272016761239/204800000000000000) (38469668521126287/4000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3485193/1048576) (3496439/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3409/1024) (5623/1048576) (by norm_num) hx2
  have hc2r : (-2458678223/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4907289447/5000000000) := cos_encl2 _ (3409/1024) (isub (-2458678223/2500000000) (-4907289447/5000000000) (imul_py (-392988661/400000000) (-9824575261/10000000000) pt66.1 hd2.1 (by norm_num)) (imul_nx (-9996367/10000000000) (9996367/10000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-479201411/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-56606517/312500000) := sin_encl2 _ (3409/1024) (iadd (-479201411/2500000000) (-56606517/312500000) (imul_py (-116507531/625000000) (-466023423/2500000000) pt66.2 hd2.1 (by norm_num)) (imul_nx (-13171287/2500000000) (13171287/2500000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2458678223/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4907289447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-479201411/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-56606517/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1221331811/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3014254009/5000000000) := imul_px (-1221331811/2000000000) (-3014254009/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-297550083/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1112639783/10000000000) := imul_px (-297550083/2500000000) (-1112639783/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (778668189/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1985745991/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-297550083/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1112639783/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3r : (3118410981381784753/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (121945964042258889/8000000000000000) := imul_nn (3118410981381784753/204800000000000000) (121945964042258889/8000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1394625/524288) (1403455/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5465/2048) (4415/524288) (by norm_num) hx3
  have hc3r : (-2234952701/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-553921883/625000000) := cos_encl2 _ (5465/2048) (isub (-2234952701/2500000000) (-553921883/625000000) (imul_py (-139084973/156250000) (-445056133/500000000) pt67.1 hd3.1 (by norm_num)) (imul_px (-9593133/2500000000) (9593133/2500000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (179267067/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (185270211/400000000) := sin_encl2 _ (5465/2048) (iadd (179267067/400000000) (185270211/400000000) (imul_nn (4556635191/10000000000) (4556796759/10000000000) pt67.2 hd3.1 (by norm_num)) (imul_nx (-18739629/2500000000) (18739629/2500000000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2234952701/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-553921883/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (179267067/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (185270211/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4200564099/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4093478151/10000000000) := imul_px (-4200564099/10000000000) (-4093478151/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1034986053/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (87053229/400000000) := imul_nn (1034986053/5000000000) (87053229/400000000) hp3 hs3 (by norm_num)
  have hS3 : (-153611577/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-121986169/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (439885887/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (531845471/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4r : (3934996544036162283/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7693933704220329/400000000000000) := imul_nn (3934996544036162283/204800000000000000) (7693933704220329/400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (95497/262144) (101111/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (3/8) (2807/262144) (by norm_num) hx4
  have hc4r : (4632661417/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9344296153/10000000000) := cos_encl2 _ (3/8) (isub (4632661417/5000000000) (9344296153/10000000000) (imul_nn (9304542767/10000000000) (465253811/500000000) pt68.1 hd4.1 (by norm_num)) (imul_px (-39219933/10000000000) (39219933/10000000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3562877899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3762362701/10000000000) := sin_encl2 _ (3/8) (iadd (3562877899/10000000000) (3762362701/10000000000) (imul_nn (3662515309/10000000000) (3662725291/10000000000) pt68.2 hd4.1 (by norm_num)) (imul_px (-9963741/1000000000) (9963741/1000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4632661417/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9344296153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3562877899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3762362701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (436965323/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3602720323/10000000000) := imul_nn (436965323/1250000000) (3602720323/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1344241637/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1450589787/10000000000) := imul_nn (1344241637/10000000000) (1450589787/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (318849943/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1740367077/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2224013411/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2514280729/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp43 rp44 h1 h2
  have hx5r : (9136779028883089059/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (17864760828028389/800000000000000) := imul_nn (9136779028883089059/409600000000000000) (17864760828028389/800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (885/256) (3565/1024) hx5r (by norm_num)
  have hd5 := dtrig _ (7105/2048) (25/2048) (by norm_num) hx5
  have hc5r : (-9507310421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9428036931/10000000000) := cos_encl2 _ (7105/2048) (isub (-9507310421/10000000000) (-9428036931/10000000000) (imul_py (-2367006597/2500000000) (-2366830241/2500000000) pt69.1 hd5.1 (by norm_num)) (imul_nx (-39284033/10000000000) (39284033/10000000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3333724459/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3102331699/10000000000) := sin_encl2 _ (7105/2048) (iadd (-3333724459/10000000000) (-3102331699/10000000000) (imul_py (-643629593/2000000000) (-3217908193/10000000000) pt69.2 hd5.1 (by norm_num)) (imul_nx (-57788247/5000000000) (57788247/5000000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9507310421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9428036931/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3333724459/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3102331699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3144242473/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1520294793/5000000000) := imul_px (-3144242473/10000000000) (-1520294793/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1102524013/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-50025883/500000000) := imul_px (-1102524013/10000000000) (-50025883/500000000) hp5 hs5 (by norm_num)
  have hS5 : (44256957/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (55018071/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (560744699/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1513763069/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp46 rp47 h1 h2
  have hx6r : (10171818506802365917/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (39777060216882579/1600000000000000) := imul_nn (10171818506802365917/409600000000000000) (39777060216882579/1600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6274661/1048576) (6303131/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12283/2048) (14235/1048576) (by norm_num) hx6
  have hc6r : (9555718123/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9633102913/10000000000) := cos_encl2 _ (12283/2048) (isub (9555718123/10000000000) (9633102913/10000000000) (imul_nn (1918793689/2000000000) (9594852591/10000000000) pt70.1 hd6.1 (by norm_num)) (imul_nx (-19125161/5000000000) (19125161/5000000000) pt70.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-184240233/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343536607/5000000000) := sin_encl2 _ (12283/2048) (iadd (-184240233/625000000) (-1343536607/5000000000) (imul_py (-2817588289/10000000000) (-2817328653/10000000000) pt70.2 hd6.1 (by norm_num)) (imul_px (-130255439/10000000000) (130255439/10000000000) pt70.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9555718123/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9633102913/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-184240233/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1343536607/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (542194957/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2810525087/10000000000) := imul_nn (542194957/2000000000) (2810525087/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-430027003/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-762327607/10000000000) := imul_px (-430027003/5000000000) (-762327607/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1377615871/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (650133931/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (255308/9765625) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (375717731/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7r : (11046931916181709583/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (53999006636309661/2000000000000000) := imul_nn (11046931916181709583/409600000000000000) (53999006636309661/2000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1926553/1048576) (1957479/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3793/2048) (15463/1048576) (by norm_num) hx7
  have hc7r : (-364660339/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2633636111/10000000000) := cos_encl2 _ (3793/2048) (isub (-364660339/1250000000) (-2633636111/10000000000) (imul_py (-2775610311/10000000000) (-86728391/312500000) pt71.1 hd7.1 (by norm_num)) (imul_px (-141672401/10000000000) (141672401/10000000000) pt71.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9565104469/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4824005533/5000000000) := sin_encl2 _ (3793/2048) (iadd (9565104469/10000000000) (4824005533/5000000000) (imul_nn (2401508867/2500000000) (9607080067/10000000000) pt71.2 hd7.1 (by norm_num)) (imul_nx (-40930999/10000000000) (40930999/10000000000) pt71.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-364660339/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2633636111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9565104469/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4824005533/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-47846909/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-670418391/10000000000) := imul_px (-47846909/625000000) (-670418391/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2434892933/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (50636437/200000000) := imul_nn (2434892933/10000000000) (50636437/200000000) hp7 hs7 (by norm_num)
  have hS7 : (994840599/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (20158213/78125000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (107853133/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (102601791/312500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp52 rp53 h1 h2
  have hx8r : (11804989632111120977/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (230818011126560697/8000000000000000) := imul_nn (11804989632111120977/409600000000000000) (230818011126560697/8000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3866845/1048576) (3900195/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7585/2048) (16675/1048576) (by norm_num) hx8
  have hc8r : (-854654459/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2093996627/2500000000) := cos_encl2 _ (7585/2048) (isub (-854654459/1000000000) (-2093996627/2500000000) (imul_py (-4230900263/5000000000) (-2115182643/2500000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-662063/78125000) (662063/78125000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5463534941/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-207749329/400000000) := sin_encl2 _ (7585/2048) (iadd (-5463534941/10000000000) (-207749329/400000000) (imul_py (-1065794199/2000000000) (-5328297171/10000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-67281973/5000000000) (67281973/5000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-854654459/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2093996627/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5463534941/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-207749329/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-81842047/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1941112003/10000000000) := imul_px (-81842047/400000000) (-1941112003/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-261595127/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-601816747/5000000000) := imul_px (-261595127/2000000000) (-601816747/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-56369977/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (639139261/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (138835269/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1039811909/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp55 rp56 h1 h2
  have hx9r : (3118410981383101817/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (243891928084419321/8000000000000000) := imul_nn (3118410981383101817/102400000000000000) (243891928084419321/8000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1394625/262144) (1403455/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5465/1024) (4415/262144) (by norm_num) hx9
  have hc9r : (2854831553/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5983748949/10000000000) := cos_encl2 _ (5465/1024) (isub (2854831553/5000000000) (5983748949/10000000000) (imul_nn (2923145697/5000000000) (5847120661/10000000000) pt73.1 hd9.1 (by norm_num)) (imul_nx (-2134817/156250000) (2134817/156250000) pt73.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4105442783/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8012781917/10000000000) := sin_encl2 _ (5465/1024) (iadd (-4105442783/5000000000) (-8012781917/10000000000) (imul_py (-2028102253/2500000000) (-8111258471/10000000000) pt73.2 hd9.1 (by norm_num)) (imul_px (-49238277/5000000000) (49238277/5000000000) pt73.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2854831553/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5983748949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4105442783/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8012781917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1218031373/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1321088617/10000000000) := imul_nn (1218031373/10000000000) (1321088617/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-362558909/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1709351249/10000000000) := imul_px (-362558909/2000000000) (-1709351249/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (290415349/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (980113939/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-84888371/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (370272569/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp58 rp59 h1 h2
  have hx10r : (1307177557292188547/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (127793472661219059/4000000000000000) := imul_nn (1307177557292188547/40960000000000000) (127793472661219059/4000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (521755/1048576) (558565/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1055/2048) (18405/1048576) (by norm_num) hx10
  have hc10r : (8614440781/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8788726207/10000000000) := cos_encl2 _ (1055/2048) (isub (8614440781/10000000000) (8788726207/10000000000) (imul_nn (8700913233/10000000000) (1740450751/2000000000) pt74.1 hd10.1 (by norm_num)) (imul_px (-21618113/2500000000) (21618113/2500000000) pt74.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4773034169/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5079283527/10000000000) := sin_encl2 _ (1055/2048) (iadd (4773034169/10000000000) (5079283527/10000000000) (imul_nn (2462889699/5000000000) (2463269149/5000000000) pt74.2 hd10.1 (by norm_num)) (imul_px (-152745229/10000000000) (152745229/10000000000) pt74.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8614440781/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8788726207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4773034169/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5079283527/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1706481957/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (90239417/500000000) := imul_nn (1706481957/10000000000) (90239417/500000000) hp10 hc10 (by norm_num)
  have hi10 : (59094787/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (260761101/2500000000) := imul_nn (59094787/625000000) (260761101/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2868143353/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1882508109/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (521074737/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1413316973/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp61 rp62 h1 h2
  have hx11r : (6806425731835516409/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (266166375280718193/8000000000000000) := imul_nn (6806425731835516409/204800000000000000) (266166375280718193/8000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1906909/1048576) (1945379/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1881/1024) (19235/1048576) (by norm_num) hx11
  have hc11r : (-561372053/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2452453711/10000000000) := cos_encl2 _ (1881/1024) (isub (-561372053/2000000000) (-2452453711/10000000000) (imul_py (-2629878227/10000000000) (-2629435749/10000000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-88491019/5000000000) (88491019/5000000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9598125963/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9696233819/10000000000) := sin_encl2 _ (1881/1024) (iadd (9598125963/10000000000) (9696233819/10000000000) (imul_nn (4823184127/5000000000) (1205998941/1250000000) pt75.2 hd11.1 (by norm_num)) (imul_nx (-48242291/10000000000) (48242291/10000000000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-561372053/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2452453711/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9598125963/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9696233819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-539838257/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-3634639/80000000) := imul_px (-539838257/10000000000) (-3634639/80000000) hp11 hc11 (by norm_num)
  have hi11 : (1778103027/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (932429381/5000000000) := imul_nn (1778103027/10000000000) (932429381/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (291038137/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3310686343/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (574794441/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (655635147/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp64 rp65 h1 h2
  have hx12r : (14106815050841156651/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (275824638126567123/8000000000000000) := imul_nn (14106815050841156651/409600000000000000) (275824638126567123/8000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (24777/8192) (25087/8192) hx12r (by norm_num)
  have hd12 := dtrig _ (6233/2048) (155/8192) (by norm_num) hx12
  have hc12r : (-623151499/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9931565887/10000000000) := cos_encl2 _ (6233/2048) (isub (-623151499/625000000) (-9931565887/10000000000) (imul_py (-9951885631/10000000000) (-124376303/125000000) pt76.1 hd12.1 (by norm_num)) (imul_px (-18538353/10000000000) (18538353/10000000000) pt76.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (395653903/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (46723217/400000000) := sin_encl2 _ (6233/2048) (iadd (395653903/5000000000) (46723217/400000000) (imul_nn (122450803/1250000000) (979781807/10000000000) pt76.2 hd12.1 (by norm_num)) (imul_nx (-94149309/5000000000) (94149309/5000000000) pt76.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-623151499/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9931565887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (395653903/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (46723217/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-903122951/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-216335617/1250000000) := imul_px (-903122951/5000000000) (-216335617/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (34473529/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (105804953/5000000000) := imul_nn (34473529/2500000000) (105804953/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (261029597/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1580001407/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (60926797/250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3489785641/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-12343761/250000000) (-154986323/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (33777483063/10000000000) (48420775769/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-2709368853/1250000000) (-649006851/312500000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (11608781799/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (13748785107/5000000000) := iadd (11608781799/10000000000) (13748785107/5000000000) (iadd (33283732623/10000000000) (24132894723/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7235669053/10000000000) (21922519523/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-1090558013/10000000000) (-361752857/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (103420587/625000000) (317414859/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (1083971179/2000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (1334896759/625000000) := isub (1083971179/2000000000) (1334896759/625000000) (isub (7959174767/10000000000) (719158673/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (45/64) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (51379709/1000000000) (112890369/2000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (382238719/2000000000) (1468043723/5000000000) hT hi12 (by norm_num)
  have hY := iadd (484998137/2000000000) (3500539291/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-25061661891/10000000000) (-4797411319/2000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-2066503/312500000) (-8187463/2000000000) hM hi12 (by norm_num)
  have hYI := isub (-781897643/312500000) (-23920928499/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-225/1024) (-209/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-197361/1024) (-961499558687/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6496810913/1250000000) (1443/256) hT h2s (by norm_num)
  have g1 := imul_nx (166405280219/5000000000) (348127438931/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (358348799/5000000000) (47711421/400000000) hwi hi12 (by norm_num)
  have hZ := iadd (83381814509/2500000000) (43665028057/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-10181300143/10000000000) (-8995146223/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-10196177407/2500000000) (-5303405267/2000000000) hw hi12 (by norm_num)
  have hZI := isub (1020982887/625000000) (6357912681/2000000000) g3 g4 (by norm_num)
  have hPR2 : (12174673667/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (5742181953/2000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (17493762687/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (34089471289/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12174673667/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (17493762687/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (11/16) (45/64) (111/8) (3039367/16777216) (12174673667/10000000000) (17493762687/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (45/64) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (14177/1024) ≤ t) (h4 : t ≤ (111/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14177/1024) ≤ t ∧ t ≤ (111/8) := ⟨h3, h4⟩
  have hM : (-19/64) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2576311/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4913373789392570739/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (38469668521126287/4000000000000000) := imul_nn (4913373789392570739/512000000000000000) (38469668521126287/4000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3474171/1048576) (3496197/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6807/2048) (11013/1048576) (by norm_num) hx2
  have hc2r : (-4926805567/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4907510349/5000000000) := cos_encl2 _ (6807/2048) (isub (-4926805567/5000000000) (-4907510349/5000000000) (imul_py (-1229323391/1250000000) (-307313897/312500000) pt77.1 hd2.1 (by norm_num)) (imul_nx (-9512003/5000000000) (9512003/5000000000) pt77.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1914615239/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1707933631/10000000000) := sin_encl2 _ (6807/2048) (iadd (-1914615239/10000000000) (-1707933631/10000000000) (imul_py (-1811324387/10000000000) (-1811224483/10000000000) pt77.2 hd2.1 (by norm_num)) (imul_nx (-25822713/2500000000) (25822713/2500000000) pt77.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4926805567/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4907510349/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1914615239/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1707933631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6052486123/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-29819187/50000000) := imul_px (-6052486123/10000000000) (-29819187/50000000) hp2 hc2 (by norm_num)
  have hi2 : (-588017023/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-6486129/62500000) := imul_px (-588017023/5000000000) (-6486129/62500000) hp2 hs2 (by norm_num)
  have hS2 : (3947513877/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (20180813/50000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-588017023/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-6486129/62500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7748973/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7787513208217291253/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (121945964042258889/8000000000000000) := imul_nn (7787513208217291253/512000000000000000) (121945964042258889/8000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1385921/524288) (1403455/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (681/256) (8767/524288) (by norm_num) hx3
  have hc3r : (-4470368741/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8784637489/10000000000) := cos_encl2 _ (681/256) (isub (-4470368741/5000000000) (-8784637489/10000000000) (imul_py (-8863307067/10000000000) (-138469811/156250000) pt78.1 hd3.1 (by norm_num)) (imul_px (-15486083/2000000000) (15486083/2000000000) pt78.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (56020883/125000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778737603/10000000000) := sin_encl2 _ (681/256) (iadd (56020883/125000000) (4778737603/10000000000) (imul_nn (1157470107/2500000000) (926105563/2000000000) pt78.2 hd3.1 (by norm_num)) (imul_nx (-37052447/2500000000) (37052447/2500000000) pt78.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4470368741/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8784637489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (56020883/125000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4778737603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-825900237/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-797669163/2000000000) := imul_px (-825900237/2000000000) (-797669163/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (508684973/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1103589197/5000000000) := imul_nn (508684973/2500000000) (1103589197/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-45496827/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9563357/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (429352923/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (584698877/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6329897/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9826747578791733783/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7693933704220329/400000000000000) := imul_nn (9826747578791733783/512000000000000000) (7693933704220329/400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (179953/524288) (201999/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (373/1024) (11023/524288) (by norm_num) hx4
  have hc4r : (1853383469/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9418786021/10000000000) := cos_encl2 _ (373/1024) (isub (1853383469/2000000000) (9418786021/10000000000) (imul_nn (4670909547/5000000000) (583992767/625000000) pt79.1 hd4.1 (by norm_num)) (imul_px (-74901749/10000000000) (74901749/10000000000) pt79.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3365319217/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1879505707/5000000000) := sin_encl2 _ (373/1024) (iadd (3365319217/10000000000) (1879505707/5000000000) (imul_nn (1780885809/5000000000) (3562559013/10000000000) pt79.2 hd4.1 (by norm_num)) (imul_px (-196452401/10000000000) (196452401/10000000000) pt79.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1853383469/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9418786021/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3365319217/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1879505707/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (427675613/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1776812833/5000000000) := imul_nn (427675613/1250000000) (1776812833/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (155312161/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1418242161/10000000000) := imul_nn (155312161/1250000000) (1418242161/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (809854399/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3601442451/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1050601567/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (517527983/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2705371/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22817001284565008559/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (17864760828028389/800000000000000) := imul_nn (22817001284565008559/1024000000000000000) (17864760828028389/800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (224963/65536) (228157/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (885/256) (1597/65536) (by norm_num) hx5
  have hc5r : (-598887663/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714091439/5000000000) := cos_encl2 _ (885/256) (isub (-598887663/625000000) (-4714091439/5000000000) (imul_py (-9506604031/10000000000) (-1900756291/2000000000) pt80.1 hd5.1 (by norm_num)) (imul_nx (-75598577/10000000000) (75598577/10000000000) pt80.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3333994221/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-143487691/500000000) := sin_encl2 _ (885/256) (iadd (-3333994221/10000000000) (-143487691/500000000) (imul_py (-3102334573/10000000000) (-775353367/2500000000) pt80.2 hd5.1 (by norm_num)) (imul_nx (-1809841/78125000) (1809841/78125000) pt80.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-598887663/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4714091439/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3333994221/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-143487691/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3090311653/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-148256281/500000000) := imul_px (-3090311653/10000000000) (-148256281/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-107523099/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-451263021/5000000000) := imul_px (-107523099/1000000000) (-451263021/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (149105943/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (636316831/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (64123259/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1685113873/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1189933/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25401773995232894417/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (39777060216882579/1600000000000000) := imul_nn (25401773995232894417/1024000000000000000) (39777060216882579/1600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6246013/1048576) (6303107/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12255/2048) (28547/1048576) (by norm_num) hx6
  have hc6r : (9471622653/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4817853463/5000000000) := cos_encl2 _ (12255/2048) (isub (9471622653/10000000000) (4817853463/5000000000) (imul_nn (382075769/400000000) (4777717677/5000000000) pt81.1 hd6.1 (by norm_num)) (imul_nx (-20067893/2500000000) (20067893/2500000000) pt81.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3208642839/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2687265481/10000000000) := sin_encl2 _ (12255/2048) (iadd (-3208642839/10000000000) (-2687265481/10000000000) (imul_py (-5897001/20000000) (-147370391/500000000) pt81.2 hd6.1 (by norm_num)) (imul_px (-260142339/10000000000) (260142339/10000000000) pt81.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9471622653/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4817853463/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3208642839/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2687265481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1306465567/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (683417657/2500000000) := imul_nn (1306465567/5000000000) (683417657/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-36411953/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-370667197/5000000000) := imul_px (-36411953/400000000) (-370667197/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2762037077/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3369987459/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (115673319/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (943779479/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4270813/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27587168183143931083/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (53999006636309661/2000000000000000) := imul_nn (27587168183143931083/1024000000000000000) (53999006636309661/2000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (473917/262144) (489411/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3763/2048) (7747/262144) (by norm_num) hx7
  have hc7r : (-1459836373/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-234835449/1000000000) := cos_encl2 _ (3763/2048) (isub (-1459836373/5000000000) (-234835449/1000000000) (imul_py (-2634588847/10000000000) (-2633438389/10000000000) pt82.1 hd7.1 (by norm_num)) (imul_px (-285083899/10000000000) (285083899/10000000000) pt82.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (956463521/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9724564839/10000000000) := sin_encl2 _ (3763/2048) (iadd (956463521/1000000000) (9724564839/10000000000) (imul_nn (9642493791/10000000000) (4823353129/5000000000) pt82.2 hd7.1 (by norm_num)) (imul_nx (-77858581/10000000000) (77858581/10000000000) pt82.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1459836373/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-234835449/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (956463521/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9724564839/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-743232747/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-289947359/5000000000) := imul_px (-743232747/10000000000) (-289947359/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2361858683/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2475488063/10000000000) := imul_nn (2361858683/10000000000) (2475488063/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (201880433/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2790092741/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1238766001/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1709633771/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29480242736381779477/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (230818011126560697/8000000000000000) := imul_nn (29480242736381779477/1024000000000000000) (230818011126560697/8000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3834077/1048576) (3900195/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7553/2048) (33059/1048576) (by norm_num) hx8
  have hc8r : (-4353924931/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2093990653/2500000000) := cos_encl2 _ (7553/2048) (isub (-4353924931/5000000000) (-2093990653/2500000000) (imul_py (-2136007349/2500000000) (-4269891539/5000000000) pt83.1 hd8.1 (by norm_num)) (imul_nx (-81910233/5000000000) (81910233/5000000000) pt83.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2732741149/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2462077883/5000000000) := sin_encl2 _ (7553/2048) (iadd (-2732741149/5000000000) (-2462077883/5000000000) (imul_py (-2598055123/5000000000) (-2596763909/5000000000) pt83.2 hd8.1 (by norm_num)) (imul_nx (-67343013/2500000000) (67343013/2500000000) pt83.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4353924931/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2093990653/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2732741149/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2462077883/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1009011513/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-469762663/2500000000) := imul_px (-1009011513/5000000000) (-469762663/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1266612229/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1104677579/10000000000) := imul_px (-1266612229/10000000000) (-1104677579/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (97663/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (911042089/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1210919773/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2314589963/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (223691/1048576) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7787513208220580317/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (243891928084419321/8000000000000000) := imul_nn (7787513208220580317/256000000000000000) (243891928084419321/8000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1385921/262144) (1403455/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (681/128) (8767/262144) (by norm_num) hx9
  have hc9r : (5433932479/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5986158251/10000000000) := cos_encl2 _ (681/128) (isub (5433932479/10000000000) (5986158251/10000000000) (imul_nn (5708448297/10000000000) (5711642433/10000000000) pt84.1 hd9.1 (by norm_num)) (imul_nx (-137257909/5000000000) (137257909/5000000000) pt84.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4199687507/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4006375283/5000000000) := sin_encl2 _ (681/128) (iadd (-4199687507/5000000000) (-4006375283/5000000000) (imul_py (-410417899/500000000) (-20509419/25000000) pt84.2 hd9.1 (by norm_num)) (imul_px (-95508517/5000000000) (95508517/5000000000) pt84.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5433932479/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5986158251/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4199687507/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4006375283/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1120087907/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (319254333/2500000000) := imul_nn (1120087907/10000000000) (319254333/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-179182491/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1651655601/10000000000) := imul_px (-179182491/1000000000) (-1651655601/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1120869211/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2188059421/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-580905137/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (331467181/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (415437/2097152) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3264374886336332047/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (127793472661219059/4000000000000000) := imul_nn (3264374886336332047/102400000000000000) (127793472661219059/4000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (485143/1048576) (558313/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1019/2048) (36585/1048576) (by norm_num) hx10
  have hc10r : (8615631179/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2238507139/2500000000) := cos_encl2 _ (1019/2048) (isub (8615631179/10000000000) (2238507139/2500000000) (imul_nn (2195538889/2500000000) (8787504179/10000000000) pt85.1 hd10.1 (by norm_num)) (imul_px (-166524377/10000000000) (166524377/10000000000) pt85.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1115828293/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2539706661/5000000000) := sin_encl2 _ (1019/2048) (iadd (1115828293/2500000000) (2539706661/5000000000) (imul_nn (476991073/1000000000) (1193203941/2500000000) pt85.2 hd10.1 (by norm_num)) (imul_px (-153298779/5000000000) (153298779/5000000000) pt85.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8615631179/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2238507139/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1115828293/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2539706661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1646405533/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1773755437/10000000000) := imul_nn (1646405533/10000000000) (1773755437/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (213229401/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (503105219/5000000000) := imul_nn (213229401/2500000000) (503105219/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (345909343/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1980907429/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (272012467/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2086431/12500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (388509/2097152) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16997480641224610909/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (266166375280718193/8000000000000000) := imul_nn (16997480641224610909/512000000000000000) (266166375280718193/8000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (467099/262144) (486245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (931/512) (9573/262144) (by norm_num) hx11
  have hc11r : (-4381981/15625000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-418947787/2000000000) := cos_encl2 _ (931/512) (isub (-4381981/15625000) (-418947787/2000000000) (imul_py (-2450420341/10000000000) (-1224393217/5000000000) pt86.1 hd11.1 (by norm_num)) (imul_px (-354047499/10000000000) (354047499/10000000000) pt86.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (74993557/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2446152311/2500000000) := sin_encl2 _ (931/512) (iadd (74993557/78125000) (2446152311/2500000000) (imul_nn (605541249/625000000) (2423781139/2500000000) pt86.2 hd11.1 (by norm_num)) (imul_nx (-5592793/625000000) (5592793/625000000) pt86.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4381981/15625000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-418947787/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (74993557/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2446152311/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-51954317/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-373790781/10000000000) := imul_px (-51954317/1000000000) (-373790781/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (214112793/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1812652947/10000000000) := imul_nn (214112793/1250000000) (1812652947/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1123865787/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3588024077/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1984914811/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3481797747/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (730905/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35228521574031192151/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (275824638126567123/8000000000000000) := imul_nn (35228521574031192151/1024000000000000000) (275824638126567123/8000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (782937/262144) (802727/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3097/1024) (9895/262144) (by norm_num) hx12
  have hc12r : (-9975553993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4940109857/5000000000) := cos_encl2 _ (3097/1024) (isub (-9975553993/10000000000) (-4940109857/5000000000) (imul_py (-993142441/1000000000) (-9924349297/10000000000) pt87.1 hd12.1 (by norm_num)) (imul_px (-44129583/10000000000) (44129583/10000000000) pt87.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (396698737/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (308796393/2000000000) := sin_encl2 _ (3097/1024) (iadd (396698737/5000000000) (308796393/2000000000) (imul_nn (233654657/2000000000) (584553077/5000000000) pt87.2 hd12.1 (by norm_num)) (imul_nx (-374875811/10000000000) (374875811/10000000000) pt87.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9975553993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4940109857/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (396698737/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (308796393/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-869176661/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1656168983/10000000000) := imul_px (-869176661/5000000000) (-1656168983/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (132993023/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (134528177/5000000000) := imul_nn (132993023/10000000000) (134528177/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (127344563/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (965927547/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1058953917/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3750854101/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1327525/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2763623/16777216) := rpow_mid 13 (by norm_num) rp89 rp90 h1 h2
  have hx13r : (36363287040718912023/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (28470937867832973/800000000000000) := imul_nn (36363287040718912023/1024000000000000000) (28470937867832973/800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (536717/131072) (546931/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4233/1024) (5107/131072) (by norm_num) hx13
  have hc13r : (-1448683769/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1284539901/2500000000) := cos_encl2 _ (4233/1024) (isub (-1448683769/2500000000) (-1284539901/2500000000) (imul_py (-5468522837/10000000000) (-5464371843/10000000000) pt88.1 hd13.1 (by norm_num)) (imul_nx (-326212239/10000000000) (326212239/10000000000) pt88.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4292681439/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8152864133/10000000000) := sin_encl2 _ (4233/1024) (iadd (-4292681439/5000000000) (-8152864133/10000000000) (imul_py (-2093072771/2500000000) (-8365935927/10000000000) pt88.2 hd13.1 (by norm_num)) (imul_nx (-106535897/5000000000) (106535897/5000000000) pt88.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1448683769/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1284539901/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4292681439/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8152864133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-954536387/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-32525231/400000000) := imul_px (-954536387/10000000000) (-32525231/400000000) hp13 hc13 (by norm_num)
  have hi13 : (-707110951/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-161277219/1250000000) := imul_px (-707110951/5000000000) (-161277219/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-89031627/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1118724319/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (175921483/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2460636349/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2517329/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1311653/8388608) := rpow_mid 14 (by norm_num) rp92 rp93 h1 h2
  have hx14r : (467673947024277683/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (36616920448424109/1000000000000000) := imul_nn (467673947024277683/12800000000000000) (36616920448424109/1000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5369859/1048576) (5453821/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5285/1024) (41981/1048576) (by norm_num) hx14
  have hc14r : (198707027/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4699064071/10000000000) := cos_encl2 _ (5285/1024) (isub (198707027/500000000) (4699064071/10000000000) (imul_nn (2167431913/5000000000) (867668157/2000000000) pt91.1 hd14.1 (by norm_num)) (imul_nx (-180361643/5000000000) (180361643/5000000000) pt91.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4591809251/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8829016133/10000000000) := sin_encl2 _ (5285/1024) (iadd (-4591809251/5000000000) (-8829016133/10000000000) (imul_py (-1126240977/1250000000) (-9002706819/10000000000) pt91.2 hd14.1 (by norm_num)) (imul_px (-86845343/5000000000) (86845343/5000000000) pt91.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (198707027/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4699064071/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4591809251/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8829016133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (596297933/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (367375701/5000000000) := imul_nn (596297933/10000000000) (367375701/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-717980907/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-662372659/5000000000) := imul_px (-717980907/5000000000) (-662372659/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (75569899/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1853475721/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-366137941/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1135891031/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-110050121/2000000000) (-10627017/2500000000) hM hS14 (by norm_num)
  have e2 := imul_px (-10160327863/10000000000) (1970061007/1250000000) hT hI14 (by norm_num)
  have e3 := icmul (4174085531/5000000000) (2571629907/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-1181203703/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (812640613/312500000) := iadd (-1181203703/5000000000) (812640613/312500000) (iadd (-2677644617/2500000000) (3929494997/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (261561147/1250000000) (25716975629/10000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-6744353/200000000) (217394403/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-5025866349/2500000000) (-4636608613/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (816861169/400000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (1846306347/400000000) := isub (816861169/400000000) (1846306347/400000000) (isub (1875094773/10000000000) (26054193279/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (45/64) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (13/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-218129323/10000000000) (-167708793/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-1992397017/1000000000) (-4585184173/2500000000) hT hi14 (by norm_num)
  have hY := iadd (-20142099493/10000000000) (-3701689097/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1031947729/1250000000) (10194675703/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (18629231/500000000) (106575291/2500000000) hM hi14 (by norm_num)
  have hYI := isub (1957320167/2500000000) (9822091083/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2133789063/10000000000) (-988769531/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1927290039063/10000000000) (-383748414993/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2812210083/500000000) (777/128) hT h2s (by norm_num)
  have g1 := imul_py (-141607905827/10000000000) (-57207096663/5000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-174334739/200000000) (-7450924281/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-150324642777/10000000000) (-121865117607/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3353830119/10000000000) (223008531/500000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (10167378321/400000000) (13837574503/500000000) hw hi14 (by norm_num)
  have hZI := isub (-273397659941/10000000000) (-49944857481/2000000000) g3 g4 (by norm_num)
  have hPR2 : (1199405159/2000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (35350161759/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13883116659/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (163026257/40000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1199405159/2000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (13883116659/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (45/64) (23/32) (111/8) (1311653/8388608) (1199405159/2000000000) (13883116659/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (47/64)) (h3 : (7073/512) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7073/512) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-17/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10084419/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (2451315004046953011/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (2451315004046953011/256000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1726071/524288) (1737097/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1691/512) (5513/524288) (by norm_num) hx2
  have hc2r : (-9887318589/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9853030583/10000000000) := cos_encl2 _ (1691/512) (isub (-9887318589/10000000000) (-9853030583/10000000000) (imul_py (-987044743/1000000000) (-4934950871/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-16871159/10000000000) (16871159/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1708242269/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-30011477/200000000) := sin_encl2 _ (1691/512) (iadd (-1708242269/10000000000) (-30011477/200000000) (imul_py (-1604452411/10000000000) (-401090927/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-51894929/5000000000) (51894929/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9887318589/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9853030583/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1708242269/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-30011477/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6007770247/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-740305251/1250000000) := imul_px (-6007770247/10000000000) (-740305251/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-518984343/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-901962247/10000000000) := imul_px (-518984343/5000000000) (-901962247/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3992229753/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (509694749/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-518984343/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-901962247/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (935931/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp96 rp97 h1 h2
  have hx3r : (3885242358871474997/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (3885242358871474997/256000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (684271/262144) (693009/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (1345/512) (4369/262144) (by norm_num) hx3
  have hc3r : (-1098342213/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1724291511/2000000000) := cos_encl2 _ (1345/512) (isub (-1098342213/1250000000) (-1724291511/2000000000) (imul_py (-1740940421/2000000000) (-4351746577/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-82035599/10000000000) (82035599/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2388225619/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5067287169/10000000000) := sin_encl2 _ (1345/512) (iadd (2388225619/5000000000) (5067287169/10000000000) (imul_nn (4921527393/10000000000) (2461105507/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-29015231/2000000000) (29015231/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1098342213/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1724291511/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2388225619/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5067287169/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3989301961/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1923820827/5000000000) := imul_px (-3989301961/10000000000) (-1923820827/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2131666557/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1150309667/5000000000) := imul_nn (2131666557/10000000000) (1150309667/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (182987/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (114958169/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1093697871/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1398657087/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6061525/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp98 rp99 h1 h2
  have hx4r : (4902630008097194967/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (4902630008097194967/256000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (39481/131072) (44999/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (165/512) (2759/131072) (by norm_num) hx4
  have hc4r : (2354108589/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1193983767/1250000000) := cos_encl2 _ (165/512) (isub (2354108589/2500000000) (1193983767/1250000000) (imul_nn (4741550783/5000000000) (4742601463/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6666721/1000000000) (6666721/1000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1483401599/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (673364481/2000000000) := sin_encl2 _ (165/512) (iadd (1483401599/5000000000) (673364481/2000000000) (imul_nn (3166461973/10000000000) (316716363/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-7986351/400000000) (7986351/400000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2354108589/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1193983767/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1483401599/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (673364481/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (850527767/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3526614137/10000000000) := imul_nn (850527767/2500000000) (3526614137/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1071891293/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1243053279/10000000000) := imul_nn (1071891293/10000000000) (1243053279/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (170251943/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (150261219/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (541397291/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1320855183/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2572667/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp100 rp101 h1 h2
  have hx5r : (11383554354639790191/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (11383554354639790191/512000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1774049/524288) (1799711/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1745/512) (12831/524288) (by norm_num) hx5
  have hc5r : (-606948273/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9579327793/10000000000) := cos_encl2 _ (1745/512) (isub (-606948273/625000000) (-9579327793/10000000000) (imul_py (-4823347261/5000000000) (-9643805639/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-32238923/5000000000) (32238923/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2870717209/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-599439359/2500000000) := sin_encl2 _ (1745/512) (iadd (-2870717209/10000000000) (-599439359/2500000000) (imul_py (-1317315909/5000000000) (-2633842827/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-236085391/10000000000) (236085391/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-606948273/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9579327793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2870717209/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-599439359/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3054127573/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1468921929/5000000000) := imul_px (-3054127573/10000000000) (-1468921929/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-22570747/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-73535817/1000000000) := imul_px (-22570747/250000000) (-73535817/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (350911287/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (818686617/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (315689821/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (476588049/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2250271/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp102 rp103 h1 h2
  have hx6r : (12673114725843426833/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (12673114725843426833/512000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6189227/1048576) (6246229/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (759/128) (28501/1048576) (by norm_num) hx6
  have hc6r : (9284115801/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2368942557/2500000000) := cos_encl2 _ (759/128) (isub (9284115801/10000000000) (2368942557/2500000000) (imul_nn (2344552561/2500000000) (1876335157/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-94094443/10000000000) (94094443/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-464601841/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3205535451/10000000000) := sin_encl2 _ (759/128) (iadd (-464601841/1250000000) (-3205535451/10000000000) (imul_py (-1730907239/5000000000) (-3460535701/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-1020001/40000000) (1020001/40000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9284115801/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2368942557/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-464601841/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3205535451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2490493839/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (653519537/2500000000) := imul_nn (2490493839/10000000000) (653519537/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-205071333/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-171979033/2000000000) := imul_px (-205071333/2000000000) (-171979033/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1420702563/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (686552953/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (237402619/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1046457031/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (502355/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp104 rp105 h1 h2
  have hx7r : (13763422484261622667/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (13763422484261622667/512000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1833731/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1821/1024) (30973/1048576) (by norm_num) hx7
  have hc7r : (-587355077/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354086749/2000000000) := cos_encl2 _ (1821/1024) (isub (-587355077/2500000000) (-354086749/2000000000) (imul_py (-16096691/78125000) (-411895521/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-14452193/500000000) (14452193/500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2430078007/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9846300379/10000000000) := sin_encl2 _ (1821/1024) (iadd (2430078007/2500000000) (9846300379/10000000000) (imul_nn (9781171747/10000000000) (489272033/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-60859719/10000000000) (60859719/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-587355077/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-354086749/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2430078007/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9846300379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-580158609/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-424092409/10000000000) := imul_px (-580158609/10000000000) (-424092409/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2328418421/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2431415063/10000000000) := imul_nn (2328418421/10000000000) (2431415063/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2261246517/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (752168089/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (32072763/125000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1738936047/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3643451/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp106 rp107 h1 h2
  have hx8r : (14707890024294866773/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (14707890024294866773/512000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3767991/1048576) (3834185/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (29/8) (33097/1048576) (by norm_num) hx8
  have hc8r : (-4500435661/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-870304481/1000000000) := cos_encl2 _ (29/8) (isub (-4500435661/5000000000) (-870304481/1000000000) (imul_py (-8854163353/10000000000) (-8849752779/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-146707969/10000000000) (146707969/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2463729279/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6985923/16000000) := sin_encl2 _ (29/8) (iadd (-2463729279/5000000000) (-6985923/16000000) (imul_py (-4647987881/10000000000) (-580709069/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-279470677/10000000000) (279470677/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4500435661/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-870304481/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2463729279/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6985923/16000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2019244401/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1890010673/10000000000) := imul_px (-2019244401/10000000000) (-1890010673/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-138177499/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-948193227/10000000000) := imul_px (-138177499/1250000000) (-948193227/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (60500529/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1118661683/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (182550131/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2529678867/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (835387/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp108 rp109 h1 h2
  have hx9r : (3885242358873115933/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (3885242358873115933/128000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5474169/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1345/256) (34951/1048576) (by norm_num) hx9
  have hc9r : (1216468613/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2719998877/5000000000) := cos_encl2 _ (1345/256) (isub (1216468613/2500000000) (2719998877/5000000000) (imul_nn (5151504459/10000000000) (5154367747/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-285630007/10000000000) (285630007/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2185270209/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8392711101/10000000000) := sin_encl2 _ (1345/256) (iadd (-2185270209/2500000000) (-8392711101/10000000000) (imul_py (-1713855223/2000000000) (-4282257911/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-171804721/10000000000) (171804721/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1216468613/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2719998877/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2185270209/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8392711101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (969144883/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (224267951/2000000000) := imul_nn (969144883/10000000000) (224267951/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-900893887/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1671591221/10000000000) := imul_px (-900893887/5000000000) (-1671591221/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1211146999/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1120000719/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-170693363/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (429043823/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (773187/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1603025/8388608) := rpow_mid 10 (by norm_num) rp110 rp111 h1 h2
  have hx10r : (1628618436274026703/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (1628618436274026703/51200000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (102951/262144) (121305/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (219/512) (9177/262144) (by norm_num) hx10
  have hc10r : (8948288679/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (924429353/1000000000) := cos_encl2 _ (219/512) (isub (8948288679/10000000000) (924429353/1000000000) (imul_nn (227337583/250000000) (9099078889/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-145214641/10000000000) (145214641/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3827025993/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2233319691/5000000000) := sin_encl2 _ (219/512) (iadd (3827025993/10000000000) (2233319691/5000000000) (imul_nn (4145561787/10000000000) (1037025897/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-159267897/5000000000) (159267897/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8948288679/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (924429353/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3827025993/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2233319691/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1649546737/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (176654263/1000000000) := imul_nn (1649546737/10000000000) (176654263/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (88185273/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (853554559/10000000000) := imul_nn (88185273/1250000000) (853554559/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (357586717/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1001636017/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (182047729/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (342328441/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1441839/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (187111/1048576) := rpow_mid 11 (by norm_num) rp112 rp113 h1 h2
  have hx11r : (8480156632248125341/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33994961282475151551/1024000000000000000) := imul_nn (8480156632248125341/256000000000000000) (33994961282475151551/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1792731/1048576) (1869093/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (447/256) (38181/1048576) (by norm_num) hx11
  have hc11r : (-262819027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-346077961/2500000000) := cos_encl2 _ (447/256) (isub (-262819027/1250000000) (-346077961/2500000000) (imul_py (-348802021/2000000000) (-348570791/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-358542111/10000000000) (358542111/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9776716141/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9910250429/10000000000) := sin_encl2 _ (447/256) (iadd (9776716141/10000000000) (9910250429/10000000000) (imul_nn (4920109727/5000000000) (2461686779/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-63503313/10000000000) (63503313/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-262819027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-346077961/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9776716141/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9910250429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-375185631/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-118968177/5000000000) := imul_px (-375185631/10000000000) (-118968177/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (210053483/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (442103593/2500000000) := imul_nn (210053483/1250000000) (442103593/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (497101621/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1884303857/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1022261661/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3480056577/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-26498023/250000000) (-66021309/1000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (14121985797/5000000000) (48180431731/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-4127041941/10000000000) (-1308649947/5000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (23057008733/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (44902918747/10000000000) := iadd (23057008733/10000000000) (44902918747/10000000000) (iadd (13592025337/5000000000) (47520218641/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4291991901/1250000000) (26087671661/5000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-978765913/10000000000) (-543076507/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (2310588313/1250000000) (4863139523/2500000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (15426453623/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (34669402731/10000000000) := isub (15426453623/10000000000) (34669402731/10000000000) (isub (6975802343/2000000000) (10630821847/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (47/64) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (15800461/2500000000) (105520959/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (23214191957/10000000000) (2448321343/1000000000) hT hi11 (by norm_num)
  have hY := iadd (23277393801/10000000000) (24588734389/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-649292809/1250000000) (-3286960609/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-497366543/10000000000) (-446363651/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-4747978821/10000000000) (-1394797033/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-258178711/1250000000) (-1909179687/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-239853745699/1250000000) (-382060066223/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (60438232421/10000000000) (32448577881/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (45452989583/10000000000) (71991743143/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (10156208981/10000000000) (1434563287/1250000000) hwi hi11 (by norm_num)
  have hZ := iadd (13902299641/2500000000) (83468249439/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1217424017/5000000000) (-719022633/5000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-169664324429/5000000000) (-321012190501/10000000000) hw hi11 (by norm_num)
  have hZI := isub (318577342467/10000000000) (42236325449/1250000000) g3 g4 (by norm_num)
  have hPR2 : (2236784669/2000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (33896557071/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (19234715371/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (19801584721/5000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2236784669/2000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (19234715371/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (23/32) (47/64) (14177/1024) (187111/1048576) (2236784669/2000000000) (19234715371/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (47/64) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (7073/512) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7073/512) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-17/64) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1260553/2097152) := rpow_mid 2 (by norm_num) rp114 rp115 h1 h2
  have hx2r : (2451315004046953011/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (2451315004046953011/256000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1726071/524288) (1737097/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1691/512) (5513/524288) (by norm_num) hx2
  have hc2r : (-9887318589/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9853030583/10000000000) := cos_encl2 _ (1691/512) (isub (-9887318589/10000000000) (-9853030583/10000000000) (imul_py (-987044743/1000000000) (-4934950871/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-16871159/10000000000) (16871159/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1708242269/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-30011477/200000000) := sin_encl2 _ (1691/512) (iadd (-1708242269/10000000000) (-30011477/200000000) (imul_py (-1604452411/10000000000) (-401090927/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-51894929/5000000000) (51894929/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9887318589/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9853030583/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1708242269/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-30011477/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5943054729/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-234345827/400000000) := imul_px (-5943054729/10000000000) (-234345827/400000000) hp2 hc2 (by norm_num)
  have hi2 : (-1026787719/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-446123171/5000000000) := imul_px (-1026787719/10000000000) (-446123171/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (4056945271/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (165654173/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1026787719/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-446123171/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7487453/16777216) := rpow_mid 3 (by norm_num) rp116 rp117 h1 h2
  have hx3r : (3885242358871474997/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (3885242358871474997/256000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (684271/262144) (693009/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (1345/512) (4369/262144) (by norm_num) hx3
  have hc3r : (-1098342213/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1724291511/2000000000) := cos_encl2 _ (1345/512) (isub (-1098342213/1250000000) (-1724291511/2000000000) (imul_py (-1740940421/2000000000) (-4351746577/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-82035599/10000000000) (82035599/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2388225619/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5067287169/10000000000) := sin_encl2 _ (1345/512) (iadd (2388225619/5000000000) (5067287169/10000000000) (imul_nn (4921527393/10000000000) (2461105507/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-29015231/2000000000) (29015231/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1098342213/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1724291511/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2388225619/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5067287169/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1960703301/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-75643151/200000000) := imul_px (-1960703301/5000000000) (-75643151/200000000) hp3 hc3 (by norm_num)
  have hi3 : (2095387119/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2261464269/10000000000) := imul_nn (2095387119/10000000000) (2261464269/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (135538669/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (14367871/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5342997/50000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1369217927/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3030765/8388608) := rpow_mid 4 (by norm_num) rp118 rp119 h1 h2
  have hx4r : (4902630008097194967/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (4902630008097194967/256000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (39481/131072) (44999/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (165/512) (2759/131072) (by norm_num) hx4
  have hc4r : (2354108589/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1193983767/1250000000) := cos_encl2 _ (165/512) (isub (2354108589/2500000000) (1193983767/1250000000) (imul_nn (4741550783/5000000000) (4742601463/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6666721/1000000000) (6666721/1000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1483401599/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (673364481/2000000000) := sin_encl2 _ (165/512) (iadd (1483401599/5000000000) (673364481/2000000000) (imul_nn (3166461973/10000000000) (316716363/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-7986351/400000000) (7986351/400000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2354108589/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1193983767/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1483401599/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (673364481/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3329210833/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (215690387/625000000) := imul_nn (3329210833/10000000000) (215690387/625000000) hp4 hc4 (by norm_num)
  have hi4 : (1048922869/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (608208627/5000000000) := imul_nn (1048922869/10000000000) (608208627/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1732374751/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3810242967/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2117522269/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2585635181/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5145339/16777216) := rpow_mid 5 (by norm_num) rp120 rp121 h1 h2
  have hx5r : (11383554354639790191/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (11383554354639790191/512000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1774049/524288) (1799711/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1745/512) (12831/524288) (by norm_num) hx5
  have hc5r : (-606948273/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9579327793/10000000000) := cos_encl2 _ (1745/512) (isub (-606948273/625000000) (-9579327793/10000000000) (imul_py (-4823347261/5000000000) (-9643805639/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-32238923/5000000000) (32238923/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2870717209/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-599439359/2500000000) := sin_encl2 _ (1745/512) (iadd (-2870717209/10000000000) (-599439359/2500000000) (imul_py (-1317315909/5000000000) (-2633842827/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-236085391/10000000000) (236085391/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-606948273/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9579327793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2870717209/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-599439359/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2978281613/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-716221393/2500000000) := imul_px (-2978281613/10000000000) (-716221393/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-35216363/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-717096317/10000000000) := imul_px (-35216363/400000000) (-717096317/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (486467889/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (189071479/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (618556597/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (116783679/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (4500547/16777216) := rpow_mid 6 (by norm_num) rp122 rp123 h1 h2
  have hx6r : (12673114725843426833/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (12673114725843426833/512000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6189227/1048576) (6246229/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (759/128) (28501/1048576) (by norm_num) hx6
  have hc6r : (9284115801/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2368942557/2500000000) := cos_encl2 _ (759/128) (isub (9284115801/10000000000) (2368942557/2500000000) (imul_nn (2344552561/2500000000) (1876335157/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-94094443/10000000000) (94094443/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-464601841/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3205535451/10000000000) := sin_encl2 _ (759/128) (iadd (-464601841/1250000000) (-3205535451/10000000000) (imul_py (-1730907239/5000000000) (-3460535701/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-1020001/40000000) (1020001/40000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9284115801/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2368942557/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-464601841/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3205535451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (484347253/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2541908579/10000000000) := imul_nn (484347253/2000000000) (2541908579/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-49852429/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-209038793/2500000000) := imul_px (-49852429/500000000) (-209038793/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1454102077/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1743632987/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (120032307/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (258095923/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4018845/16777216) := rpow_mid 7 (by norm_num) rp124 rp125 h1 h2
  have hx7r : (13763422484261622667/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (13763422484261622667/512000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1833731/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1821/1024) (30973/1048576) (by norm_num) hx7
  have hc7r : (-587355077/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354086749/2000000000) := cos_encl2 _ (1821/1024) (isub (-587355077/2500000000) (-354086749/2000000000) (imul_py (-16096691/78125000) (-411895521/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-14452193/500000000) (14452193/500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2430078007/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9846300379/10000000000) := sin_encl2 _ (1821/1024) (iadd (2430078007/2500000000) (9846300379/10000000000) (imul_nn (9781171747/10000000000) (489272033/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-60859719/10000000000) (60859719/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-587355077/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-354086749/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2430078007/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9846300379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-562784437/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-411392029/10000000000) := imul_px (-562784437/10000000000) (-411392029/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (564672203/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2358600799/10000000000) := imul_nn (564672203/2500000000) (2358600799/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2345419717/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (615174789/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1249376713/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3390984491/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (56929/262144) := rpow_mid 8 (by norm_num) rp126 rp127 h1 h2
  have hx8r : (14707890024294866773/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (14707890024294866773/512000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3767991/1048576) (3834185/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (29/8) (33097/1048576) (by norm_num) hx8
  have hc8r : (-4500435661/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-870304481/1000000000) := cos_encl2 _ (29/8) (isub (-4500435661/5000000000) (-870304481/1000000000) (imul_py (-8854163353/10000000000) (-8849752779/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-146707969/10000000000) (146707969/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2463729279/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6985923/16000000) := sin_encl2 _ (29/8) (iadd (-2463729279/5000000000) (-6985923/16000000) (imul_py (-4647987881/10000000000) (-580709069/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-279470677/10000000000) (279470677/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4500435661/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-870304481/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2463729279/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6985923/16000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1954691329/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-365917731/2000000000) := imul_px (-1954691329/10000000000) (-365917731/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-133760113/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-57367519/625000000) := imul_px (-133760113/1250000000) (-57367519/625000000) hp8 hs8 (by norm_num)
  have hS8 : (97682097/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (124628529/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (714336261/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2473104187/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3341553/16777216) := rpow_mid 9 (by norm_num) rp128 rp129 h1 h2
  have hx9r : (3885242358873115933/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (3885242358873115933/128000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5474169/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1345/256) (34951/1048576) (by norm_num) hx9
  have hc9r : (1216468613/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2719998877/5000000000) := cos_encl2 _ (1345/256) (isub (1216468613/2500000000) (2719998877/5000000000) (imul_nn (5151504459/10000000000) (5154367747/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-285630007/10000000000) (285630007/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2185270209/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8392711101/10000000000) := sin_encl2 _ (1345/256) (iadd (-2185270209/2500000000) (-8392711101/10000000000) (imul_py (-1713855223/2000000000) (-4282257911/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-171804721/10000000000) (171804721/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1216468613/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2719998877/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2185270209/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8392711101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (14631831/156250000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (541747833/5000000000) := imul_nn (14631831/156250000) (541747833/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-108811203/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1615176641/10000000000) := imul_px (-108811203/625000000) (-1615176641/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (331791393/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (582445239/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-156153363/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (428963773/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3092753/16777216) := rpow_mid 10 (by norm_num) rp130 rp131 h1 h2
  have hx10r : (1628618436274026703/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (1628618436274026703/51200000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (102951/262144) (121305/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (219/512) (9177/262144) (by norm_num) hx10
  have hc10r : (8948288679/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (924429353/1000000000) := cos_encl2 _ (219/512) (isub (8948288679/10000000000) (924429353/1000000000) (imul_nn (227337583/250000000) (9099078889/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-145214641/10000000000) (145214641/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3827025993/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2233319691/5000000000) := sin_encl2 _ (219/512) (iadd (3827025993/10000000000) (2233319691/5000000000) (imul_nn (4145561787/10000000000) (1037025897/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-159267897/5000000000) (159267897/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8948288679/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (924429353/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3827025993/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2233319691/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (159125427/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (852057831/5000000000) := imul_nn (159125427/1000000000) (852057831/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (680551519/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (41169561/500000000) := imul_nn (680551519/10000000000) (41169561/500000000) hp10 hs10 (by norm_num)
  have hS10 : (1459209921/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2016948309/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (368244793/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (840659383/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-107150379/1000000000) (-4560031/62500000) hM hS10 (by norm_num)
  have e2 := imul_nn (5087100431/10000000000) (1163869929/500000000) hT hI10 (by norm_num)
  have e3 := icmul (159125427/100000000) (852057831/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (19928139341/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (247430939/62500000) := iadd (19928139341/10000000000) (247430939/62500000) (iadd (4015596641/10000000000) (1127389681/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20158187053/5000000000) (27924097829/5000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-223300149/5000000000) (-46030599/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (680551519/1000000000) (41169561/50000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (1005453847/312500000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (24744640383/5000000000) := isub (1005453847/312500000) (24744640383/5000000000) (isub (5051054413/1250000000) (14073698989/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (47/64) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (15/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-452655723/10000000000) (-397813567/10000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (4700723529/5000000000) (2279925259/2000000000) hT hi10 (by norm_num)
  have hY := iadd (1789758267/2000000000) (1375226591/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (10991153761/5000000000) (5898253843/2500000000) hT hr10 (by norm_num)
  have v2 := imul_py (-218713293/10000000000) (-170137879/10000000000) hM hi10 (by norm_num)
  have hYI := isub (22152445401/10000000000) (4762345733/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-51/256) (-47/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-479689180851/2500000000) (-59694596529/312500000) hm hsq (by norm_num)
  have hwi := imul_nn (64755249023/10000000000) (69223632813/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-326978338393/10000000000) (-37995712649/1250000000) hw hr10 (by norm_num)
  have g2 := imul_nn (1101732077/2500000000) (1424953287/2500000000) hwi hi10 (by norm_num)
  have hZ := iadd (-64514282017/2000000000) (-74566472011/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (10304206651/10000000000) (5898253843/5000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-157988743937/10000000000) (-1300007947/100000000) hw hi10 (by norm_num)
  have hZI := isub (140305001351/10000000000) (169785251623/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2934784473/2500000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (16314502753/5000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4287573423/2000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (39827935163/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2934784473/2500000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4287573423/2000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (47/64) (3/4) (14177/1024) (3092753/16777216) (2934784473/2500000000) (4287573423/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

end RB2_G4x_c59
end EM

#print axioms EM.RB2_G4x_c59.tile0
#print axioms EM.RB2_G4x_c59.tile1
#print axioms EM.RB2_G4x_c59.tile2
#print axioms EM.RB2_G4x_c59.tile3
#print axioms EM.RB2_G4x_c59.tile4
#print axioms EM.RB2_G4x_c59.tile5
