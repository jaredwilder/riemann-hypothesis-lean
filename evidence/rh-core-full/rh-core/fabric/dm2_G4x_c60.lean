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
namespace RB2_G4x_c60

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

theorem pt0 : ((-1229323391/1250000000) ≤ Real.cos (6807/2048) ∧ Real.cos (6807/2048) ≤ (-9834587127/10000000000)) ∧ ((-1811324387/10000000000) ≤ Real.sin (6807/2048) ∧ Real.sin (6807/2048) ≤ (-905662193/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10084419/16777216) ≤ (((2:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (47/64) 47 64 (10084419/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2548559/4194304) :=
  rpow_hi 2 (by norm_num) (23/32) 46 64 (2548559/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-8863307067/10000000000) ≤ Real.cos (681/256) ∧ Real.cos (681/256) ≤ (-4431653533/5000000000)) ∧ ((2315263907/5000000000) ≤ Real.sin (681/256) ∧ Real.sin (681/256) ≤ (926105563/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (935931/2097152) ≤ (((3:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (47/64) 47 64 (935931/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (7617091/16777216) :=
  rpow_hi 3 (by norm_num) (23/32) 46 64 (7617091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9343884271/10000000000) ≤ Real.cos (373/1024) ∧ Real.cos (373/1024) ≤ (583992767/625000000)) ∧ ((890639753/2500000000) ≤ Real.sin (373/1024) ∧ Real.sin (373/1024) ≤ (3562559013/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6061525/16777216) ≤ (((4:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (47/64) 47 64 (6061525/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1548565/4194304) :=
  rpow_hi 4 (by norm_num) (23/32) 46 64 (1548565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9506604031/10000000000) ≤ Real.cos (885/256) ∧ Real.cos (885/256) ≤ (-950660403/1000000000)) ∧ ((-3102334573/10000000000) ≤ Real.sin (885/256) ∧ Real.sin (885/256) ≤ (-775583643/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (2572667/8388608) ≤ (((5:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (47/64) 47 64 (2572667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1319093/4194304) :=
  rpow_hi 5 (by norm_num) (23/32) 46 64 (1319093/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9555435353/10000000000) ≤ Real.cos (12255/2048) ∧ Real.cos (12255/2048) ≤ (4777717677/5000000000)) ∧ ((-5897001/20000000) ≤ Real.sin (12255/2048) ∧ Real.sin (12255/2048) ≤ (-2948500499/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (2250271/8388608) ≤ (((6:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (47/64) 47 64 (2250271/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2314163/8388608) :=
  rpow_hi 6 (by norm_num) (23/32) 46 64 (2314163/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2634588847/10000000000) ≤ Real.cos (3763/2048) ∧ Real.cos (3763/2048) ≤ (-1317294423/5000000000)) ∧ ((9646706257/10000000000) ≤ Real.sin (3763/2048) ∧ Real.sin (3763/2048) ≤ (4823353129/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (502355/2097152) ≤ (((7:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (47/64) 47 64 (502355/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2071457/8388608) :=
  rpow_hi 7 (by norm_num) (23/32) 46 64 (2071457/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-2136007349/2500000000) ≤ Real.cos (7553/2048) ∧ Real.cos (7553/2048) ≤ (-1708805879/2000000000)) ∧ ((-2598055123/5000000000) ≤ Real.sin (7553/2048) ∧ Real.sin (7553/2048) ≤ (-1039222049/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (3643451/16777216) ≤ (((8:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (47/64) 47 64 (3643451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 8 (by norm_num) (23/32) 46 64 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((89244413/156250000) ≤ Real.cos (681/128) ∧ Real.cos (681/128) ≤ (5711642433/10000000000)) ∧ ((-410417899/500000000) ≤ Real.sin (681/128) ∧ Real.sin (681/128) ≤ (-8208357979/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (835387/4194304) ≤ (((9:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (47/64) 47 64 (835387/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1729133/8388608) :=
  rpow_hi 9 (by norm_num) (23/32) 46 64 (1729133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((4393752089/5000000000) ≤ Real.cos (1019/2048) ∧ Real.cos (1019/2048) ≤ (8787504179/10000000000)) ∧ ((4772815763/10000000000) ≤ Real.sin (1019/2048) ∧ Real.sin (1019/2048) ≤ (1193203941/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (773187/4194304) ≤ (((10:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (47/64) 47 64 (773187/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1603025/8388608) :=
  rpow_hi 10 (by norm_num) (23/32) 46 64 (1603025/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2450420341/10000000000) ≤ Real.cos (931/512) ∧ Real.cos (931/512) ≤ (-122521017/500000000)) ∧ ((1939024911/2000000000) ≤ Real.sin (931/512) ∧ Real.sin (931/512) ≤ (2423781139/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1441839/8388608) ≤ (((11:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (47/64) 47 64 (1441839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (187111/1048576) :=
  rpow_hi 11 (by norm_num) (23/32) 46 64 (187111/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-993142441/1000000000) ≤ Real.cos (3097/1024) ∧ Real.cos (3097/1024) ≤ (-9931424409/10000000000)) ∧ ((1169106153/10000000000) ≤ Real.sin (3097/1024) ∧ Real.sin (3097/1024) ≤ (584553077/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1352589/8388608) ≤ (((12:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (47/64) 47 64 (1352589/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2812281/16777216) :=
  rpow_hi 12 (by norm_num) (23/32) 46 64 (2812281/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 48 64 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((2:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (1260553/2097152) :=
  rpow_hi 2 (by norm_num) (47/64) 47 64 (1260553/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 48 64 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((3:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (7487453/16777216) :=
  rpow_hi 3 (by norm_num) (47/64) 47 64 (7487453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 48 64 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((4:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (3030765/8388608) :=
  rpow_hi 4 (by norm_num) (47/64) 47 64 (3030765/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 48 64 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((5:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (5145339/16777216) :=
  rpow_hi 5 (by norm_num) (47/64) 47 64 (5145339/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 48 64 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((6:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (4500547/16777216) :=
  rpow_hi 6 (by norm_num) (47/64) 47 64 (4500547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 48 64 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((7:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (4018845/16777216) :=
  rpow_hi 7 (by norm_num) (47/64) 47 64 (4018845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 48 64 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((8:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (56929/262144) :=
  rpow_hi 8 (by norm_num) (47/64) 47 64 (56929/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 48 64 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((9:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (3341553/16777216) :=
  rpow_hi 9 (by norm_num) (47/64) 47 64 (3341553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 48 64 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((10:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (3092753/16777216) :=
  rpow_hi 10 (by norm_num) (47/64) 47 64 (3092753/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 11 (by norm_num) (3/4) 48 64 (1388817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((11:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (2883683/16777216) :=
  rpow_hi 11 (by norm_num) (47/64) 47 64 (2883683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt53 : ((-1985119503/2000000000) ≤ Real.cos (773/256) ∧ Real.cos (773/256) ≤ (-4962798757/5000000000)) ∧ ((1217585307/10000000000) ≤ Real.sin (773/256) ∧ Real.sin (773/256) ≤ (304396327/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp54 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (13/16) 13 16 (9552849/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 12 16 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt56 : ((-1426890153/2500000000) ≤ Real.cos (4461/2048) ∧ Real.cos (4461/2048) ≤ (-5707560611/10000000000)) ∧ ((8211196737/10000000000) ≤ Real.sin (4461/2048) ∧ Real.sin (4461/2048) ≤ (4105598369/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (13/16) 13 16 (6871613/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 12 16 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((9703497203/10000000000) ≤ Real.cos (773/128) ∧ Real.cos (773/128) ≤ (2425874301/2500000000)) ∧ ((-2417052341/10000000000) ≤ Real.sin (773/128) ∧ Real.sin (773/128) ≤ (-120852617/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (13/16) 13 16 (5439337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 12 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt62 : ((-1155610783/1250000000) ≤ Real.cos (5633/2048) ∧ Real.cos (5633/2048) ≤ (-9244886263/10000000000)) ∧ ((381209627/1000000000) ≤ Real.sin (5633/2048) ∧ Real.sin (5633/2048) ≤ (3812096271/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp63 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (13/16) 13 16 (2268697/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 12 16 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt65 : ((582624033/1250000000) ≤ Real.cos (2661/512) ∧ Real.cos (2661/512) ≤ (932198453/2000000000)) ∧ ((-8847324517/10000000000) ≤ Real.sin (2661/512) ∧ Real.sin (2661/512) ≤ (-2211831129/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp66 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (13/16) 13 16 (3912657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 12 16 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt68 : ((5546033143/10000000000) ≤ Real.cos (2013/2048) ∧ Real.cos (2013/2048) ≤ (693254143/1250000000)) ∧ ((8321148741/10000000000) ≤ Real.sin (2013/2048) ∧ Real.sin (2013/2048) ≤ (4160574371/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp69 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (13/16) 13 16 (3452053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 12 16 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((-4983980863/5000000000) ≤ Real.cos (3135/1024) ∧ Real.cos (3135/1024) ≤ (-398718469/400000000)) ∧ ((199959221/2500000000) ≤ Real.sin (3135/1024) ∧ Real.sin (3135/1024) ≤ (159967377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-3119927389/5000000000) ≤ Real.cos (4597/2048) ∧ Real.cos (4597/2048) ≤ (-6239854777/10000000000)) ∧ ((7814359369/10000000000) ≤ Real.sin (4597/2048) ∧ Real.sin (4597/2048) ≤ (781435937/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((9872052191/10000000000) ≤ Real.cos (3135/512) ∧ Real.cos (3135/512) ≤ (308501631/312500000)) ∧ ((-398637173/2500000000) ≤ Real.sin (3135/512) ∧ Real.sin (3135/512) ≤ (-1594548691/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-9572521827/10000000000) ≤ Real.cos (5833/2048) ∧ Real.cos (5833/2048) ≤ (-4786260913/5000000000)) ∧ ((2892546607/10000000000) ≤ Real.sin (5833/2048) ∧ Real.sin (5833/2048) ≤ (180784163/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((2797421037/5000000000) ≤ Real.cos (10867/2048) ∧ Real.cos (10867/2048) ≤ (223793683/400000000)) ∧ ((-8288410111/10000000000) ≤ Real.sin (10867/2048) ∧ Real.sin (10867/2048) ≤ (-828841011/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((2263192541/5000000000) ≤ Real.cos (2255/2048) ∧ Real.cos (2255/2048) ≤ (4526385083/10000000000)) ∧ ((557308817/625000000) ≤ Real.sin (2255/2048) ∧ Real.sin (2255/2048) ≤ (8916941073/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-9712843563/10000000000) ≤ Real.cos (2971/1024) ∧ Real.cos (2971/1024) ≤ (-4856421781/5000000000)) ∧ ((2379216241/10000000000) ≤ Real.sin (2971/1024) ∧ Real.sin (2971/1024) ≤ (1189608121/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (13/16) 13 16 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 12 16 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((-1243621559/1250000000) ≤ Real.cos (6227/2048) ∧ Real.cos (6227/2048) ≤ (-9948972471/10000000000)) ∧ ((40357339/400000000) ≤ Real.sin (6227/2048) ∧ Real.sin (6227/2048) ≤ (252233369/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 14 16 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((2:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4776427/8388608) :=
  rpow_hi 2 (by norm_num) (13/16) 13 16 (4776427/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((-2988501029/5000000000) ≤ Real.cos (4529/2048) ∧ Real.cos (4529/2048) ≤ (-5977002057/10000000000)) ∧ ((2004299229/2500000000) ≤ Real.sin (4529/2048) ∧ Real.sin (4529/2048) ≤ (8017196917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 14 16 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((3:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3435809/8388608) :=
  rpow_hi 3 (by norm_num) (13/16) 13 16 (3435809/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((1224551331/1250000000) ≤ Real.cos (6227/1024) ∧ Real.cos (6227/1024) ≤ (9796410649/10000000000)) ∧ ((-80302811/400000000) ≤ Real.sin (6227/1024) ∧ Real.sin (6227/1024) ≤ (-1003785137/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 14 16 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((4:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (2719671/8388608) :=
  rpow_hi 4 (by norm_num) (13/16) 13 16 (2719671/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((-588745703/625000000) ≤ Real.cos (5733/2048) ∧ Real.cos (5733/2048) ≤ (-9419931247/10000000000)) ∧ ((3356321691/10000000000) ≤ Real.sin (5733/2048) ∧ Real.sin (5733/2048) ≤ (839080423/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 14 16 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((5:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4537399/16777216) :=
  rpow_hi 5 (by norm_num) (13/16) 13 16 (4537399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((2568810529/5000000000) ≤ Real.cos (2689/512) ∧ Real.cos (2689/512) ≤ (5137621059/10000000000)) ∧ ((-8579326889/10000000000) ≤ Real.sin (2689/512) ∧ Real.sin (2689/512) ≤ (-1072415861/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 14 16 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((6:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1956331/8388608) :=
  rpow_hi 6 (by norm_num) (13/16) 13 16 (1956331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((5045011829/10000000000) ≤ Real.cos (1067/1024) ∧ Real.cos (1067/1024) ≤ (504501183/1000000000)) ∧ ((1079263751/1250000000) ≤ Real.sin (1067/1024) ∧ Real.sin (1067/1024) ≤ (8634110009/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 14 16 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((7:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1726029/8388608) :=
  rpow_hi 7 (by norm_num) (13/16) 13 16 (1726029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((-9543818301/10000000000) ≤ Real.cos (5813/2048) ∧ Real.cos (5813/2048) ≤ (-95438183/100000000)) ∧ ((2985888853/10000000000) ≤ Real.sin (5813/2048) ∧ Real.sin (5813/2048) ≤ (1492944427/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (7/8) 14 16 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((8:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 8 (by norm_num) (13/16) 13 16 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((-1249093947/1250000000) ≤ Real.cos (1589/512) ∧ Real.cos (1589/512) ≤ (-399710063/400000000)) ∧ ((380678281/10000000000) ≤ Real.sin (1589/512) ∧ Real.sin (1589/512) ≤ (190339141/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-1348928521/2000000000) ≤ Real.cos (4733/2048) ∧ Real.cos (4733/2048) ≤ (-1686160651/2500000000)) ∧ ((3691537489/5000000000) ≤ Real.sin (4733/2048) ∧ Real.sin (4733/2048) ≤ (7383074979/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((9971016809/10000000000) ≤ Real.cos (1589/256) ∧ Real.cos (1589/256) ≤ (997101681/1000000000)) ∧ ((-760804701/10000000000) ≤ Real.sin (1589/256) ∧ Real.sin (1589/256) ≤ (-7608047/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-9807988149/10000000000) ≤ Real.cos (377/128) ∧ Real.cos (377/128) ≤ (-2451997037/2500000000)) ∧ ((78008907/400000000) ≤ Real.sin (377/128) ∧ Real.sin (377/128) ≤ (487555669/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((6458696171/10000000000) ≤ Real.cos (11089/2048) ∧ Real.cos (11089/2048) ≤ (1614674043/2500000000)) ∧ ((-7634477309/10000000000) ≤ Real.sin (11089/2048) ∧ Real.sin (11089/2048) ≤ (-1908619327/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((3448193517/10000000000) ≤ Real.cos (39/32) ∧ Real.cos (39/32) ≤ (1724096759/5000000000)) ∧ ((1877338131/2000000000) ≤ Real.sin (39/32) ∧ Real.sin (39/32) ≤ (293334083/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-620890567/625000000) ≤ Real.cos (6199/2048) ∧ Real.cos (6199/2048) ≤ (-9934249071/10000000000)) ∧ ((286214013/2500000000) ≤ Real.sin (6199/2048) ∧ Real.sin (6199/2048) ≤ (1144856053/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (47/64)) (h3 : (14177/1024) ≤ t) (h4 : t ≤ (111/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14177/1024) ≤ t ∧ t ≤ (111/8) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-17/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10084419/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4913373789392570739/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (38469668521126287/4000000000000000) := imul_nn (4913373789392570739/512000000000000000) (38469668521126287/4000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3474171/1048576) (3496197/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6807/2048) (11013/1048576) (by norm_num) hx2
  have hc2r : (-4926805567/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4907510349/5000000000) := cos_encl2 _ (6807/2048) (isub (-4926805567/5000000000) (-4907510349/5000000000) (imul_py (-1229323391/1250000000) (-307313897/312500000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-9512003/5000000000) (9512003/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1914615239/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1707933631/10000000000) := sin_encl2 _ (6807/2048) (iadd (-1914615239/10000000000) (-1707933631/10000000000) (imul_py (-1811324387/10000000000) (-1811224483/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-25822713/2500000000) (25822713/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4926805567/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4907510349/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1914615239/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1707933631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1197457759/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2949797547/5000000000) := imul_px (-1197457759/2000000000) (-2949797547/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1163365817/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1026601693/10000000000) := imul_px (-1163365817/10000000000) (-1026601693/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (802542241/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2050202453/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1163365817/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1026601693/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (935931/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7787513208217291253/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (121945964042258889/8000000000000000) := imul_nn (7787513208217291253/512000000000000000) (121945964042258889/8000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1385921/524288) (1403455/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (681/256) (8767/524288) (by norm_num) hx3
  have hc3r : (-4470368741/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8784637489/10000000000) := cos_encl2 _ (681/256) (isub (-4470368741/5000000000) (-8784637489/10000000000) (imul_py (-8863307067/10000000000) (-138469811/156250000) pt3.1 hd3.1 (by norm_num)) (imul_px (-15486083/2000000000) (15486083/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (56020883/125000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778737603/10000000000) := sin_encl2 _ (681/256) (iadd (56020883/125000000) (4778737603/10000000000) (imul_nn (1157470107/2500000000) (926105563/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-37052447/2500000000) (37052447/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4470368741/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8784637489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (56020883/125000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4778737603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4059220017/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-784093337/2000000000) := imul_px (-4059220017/10000000000) (-784093337/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2000109903/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (216961379/1000000000) := imul_nn (2000109903/10000000000) (216961379/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-11627203/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (179938221/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (418372043/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1143012097/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6061525/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9826747578791733783/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7693933704220329/400000000000000) := imul_nn (9826747578791733783/512000000000000000) (7693933704220329/400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (179953/524288) (201999/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (373/1024) (11023/524288) (by norm_num) hx4
  have hc4r : (1853383469/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9418786021/10000000000) := cos_encl2 _ (373/1024) (isub (1853383469/2000000000) (9418786021/10000000000) (imul_nn (4670909547/5000000000) (583992767/625000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-74901749/10000000000) (74901749/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3365319217/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1879505707/5000000000) := sin_encl2 _ (373/1024) (iadd (3365319217/10000000000) (1879505707/5000000000) (imul_nn (1780885809/5000000000) (3562559013/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-196452401/10000000000) (196452401/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1853383469/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9418786021/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3365319217/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1879505707/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3348091313/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1738739297/5000000000) := imul_nn (3348091313/10000000000) (1738739297/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (303968289/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (346963019/2500000000) := imul_nn (303968289/2500000000) (346963019/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3301582501/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (731483363/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1026308621/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2530864173/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2572667/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22817001284565008559/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (17864760828028389/800000000000000) := imul_nn (22817001284565008559/1024000000000000000) (17864760828028389/800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (224963/65536) (228157/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (885/256) (1597/65536) (by norm_num) hx5
  have hc5r : (-598887663/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714091439/5000000000) := cos_encl2 _ (885/256) (isub (-598887663/625000000) (-4714091439/5000000000) (imul_py (-9506604031/10000000000) (-1900756291/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-75598577/10000000000) (75598577/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3333994221/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-143487691/500000000) := sin_encl2 _ (885/256) (iadd (-3333994221/10000000000) (-143487691/500000000) (imul_py (-3102334573/10000000000) (-775353367/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-1809841/78125000) (1809841/78125000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-598887663/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4714091439/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3333994221/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-143487691/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3013567063/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1445744929/5000000000) := imul_px (-3013567063/10000000000) (-1445744929/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-131066097/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-880112761/10000000000) := imul_px (-131066097/1250000000) (-880112761/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (144007719/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (765926957/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (502044233/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (412687853/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2250271/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25401773995232894417/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (39777060216882579/1600000000000000) := imul_nn (25401773995232894417/1024000000000000000) (39777060216882579/1600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6246013/1048576) (6303107/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12255/2048) (28547/1048576) (by norm_num) hx6
  have hc6r : (9471622653/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4817853463/5000000000) := cos_encl2 _ (12255/2048) (isub (9471622653/10000000000) (4817853463/5000000000) (imul_nn (382075769/400000000) (4777717677/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-20067893/2500000000) (20067893/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3208642839/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2687265481/10000000000) := sin_encl2 _ (12255/2048) (iadd (-3208642839/10000000000) (-2687265481/10000000000) (imul_py (-5897001/20000000) (-147370391/500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-260142339/10000000000) (260142339/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9471622653/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4817853463/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3208642839/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2687265481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1270396577/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2658199841/10000000000) := imul_nn (1270396577/5000000000) (2658199841/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-35406697/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-720867583/10000000000) := imul_px (-35406697/400000000) (-720867583/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (176800537/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1712063399/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (118921041/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (929883829/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (502355/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27587168183143931083/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (53999006636309661/2000000000000000) := imul_nn (27587168183143931083/1024000000000000000) (53999006636309661/2000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (473917/262144) (489411/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3763/2048) (7747/262144) (by norm_num) hx7
  have hc7r : (-1459836373/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-234835449/1000000000) := cos_encl2 _ (3763/2048) (isub (-1459836373/5000000000) (-234835449/1000000000) (imul_py (-2634588847/10000000000) (-2633438389/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-285083899/10000000000) (285083899/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (956463521/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9724564839/10000000000) := sin_encl2 _ (3763/2048) (iadd (956463521/1000000000) (9724564839/10000000000) (imul_nn (9642493791/10000000000) (4823353129/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-77858581/10000000000) (77858581/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1459836373/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-234835449/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (956463521/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9724564839/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-180243747/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-140632107/2500000000) := imul_px (-180243747/2500000000) (-140632107/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2291127357/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (150084629/625000000) := imul_nn (2291127357/10000000000) (150084629/625000000) hp7 hs7 (by norm_num)
  have hS7 : (526958401/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (286159837/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1205024199/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3331237893/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3643451/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29480242736381779477/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (230818011126560697/8000000000000000) := imul_nn (29480242736381779477/1024000000000000000) (230818011126560697/8000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3834077/1048576) (3900195/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7553/2048) (33059/1048576) (by norm_num) hx8
  have hc8r : (-4353924931/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2093990653/2500000000) := cos_encl2 _ (7553/2048) (isub (-4353924931/5000000000) (-2093990653/2500000000) (imul_py (-2136007349/2500000000) (-4269891539/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-81910233/5000000000) (81910233/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2732741149/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2462077883/5000000000) := sin_encl2 _ (7553/2048) (iadd (-2732741149/5000000000) (-2462077883/5000000000) (imul_py (-2598055123/5000000000) (-2596763909/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-67343013/2500000000) (67343013/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4353924931/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2093990653/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2732741149/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2462077883/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1953508327/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-113686209/625000000) := imul_px (-1953508327/10000000000) (-113686209/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-153264947/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-534681089/5000000000) := imul_px (-153264947/1250000000) (-534681089/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (154325277/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (521309513/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (591964411/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (452375143/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (835387/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7787513208220580317/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (243891928084419321/8000000000000000) := imul_nn (7787513208220580317/256000000000000000) (243891928084419321/8000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1385921/262144) (1403455/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (681/128) (8767/262144) (by norm_num) hx9
  have hc9r : (5433932479/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5986158251/10000000000) := cos_encl2 _ (681/128) (isub (5433932479/10000000000) (5986158251/10000000000) (imul_nn (5708448297/10000000000) (5711642433/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-137257909/5000000000) (137257909/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4199687507/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4006375283/5000000000) := sin_encl2 _ (681/128) (iadd (-4199687507/5000000000) (-4006375283/5000000000) (imul_py (-410417899/500000000) (-20509419/25000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-95508517/5000000000) (95508517/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5433932479/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5986158251/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4199687507/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4006375283/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (270571503/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1233919117/10000000000) := imul_nn (270571503/2500000000) (1233919117/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1731352391/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-319182761/2000000000) := imul_px (-1731352391/10000000000) (-319182761/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (1236611289/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2276538143/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-547423569/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (66596191/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (773187/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1603025/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3264374886336332047/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (127793472661219059/4000000000000000) := imul_nn (3264374886336332047/102400000000000000) (127793472661219059/4000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (485143/1048576) (558313/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1019/2048) (36585/1048576) (by norm_num) hx10
  have hc10r : (8615631179/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2238507139/2500000000) := cos_encl2 _ (1019/2048) (isub (8615631179/10000000000) (2238507139/2500000000) (imul_nn (2195538889/2500000000) (8787504179/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-166524377/10000000000) (166524377/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1115828293/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2539706661/5000000000) := sin_encl2 _ (1019/2048) (iadd (1115828293/2500000000) (2539706661/5000000000) (imul_nn (476991073/1000000000) (1193203941/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-153298779/5000000000) (153298779/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8615631179/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2238507139/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1115828293/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2539706661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1588223939/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (427768577/2500000000) := imul_nn (1588223939/10000000000) (427768577/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (102847091/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (242663221/2500000000) := imul_nn (102847091/1250000000) (242663221/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (706208807/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3987612451/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (275353159/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (818307397/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1441839/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (187111/1048576) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16997480641224610909/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (266166375280718193/8000000000000000) := imul_nn (16997480641224610909/512000000000000000) (266166375280718193/8000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (467099/262144) (486245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (931/512) (9573/262144) (by norm_num) hx11
  have hc11r : (-4381981/15625000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-418947787/2000000000) := cos_encl2 _ (931/512) (isub (-4381981/15625000) (-418947787/2000000000) (imul_py (-2450420341/10000000000) (-1224393217/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-354047499/10000000000) (354047499/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (74993557/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2446152311/2500000000) := sin_encl2 _ (931/512) (iadd (74993557/78125000) (2446152311/2500000000) (imul_nn (605541249/625000000) (2423781139/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-5592793/625000000) (5592793/625000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4381981/15625000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-418947787/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (74993557/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2446152311/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-500437529/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-36004499/1000000000) := imul_px (-500437529/10000000000) (-36004499/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (412478009/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (436498647/2500000000) := imul_nn (412478009/2500000000) (436498647/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2324397699/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3627567461/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (385053039/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1691304691/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1352589/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2812281/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35228521574031192151/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (275824638126567123/8000000000000000) := imul_nn (35228521574031192151/1024000000000000000) (275824638126567123/8000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (782937/262144) (802727/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3097/1024) (9895/262144) (by norm_num) hx12
  have hc12r : (-9975553993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4940109857/5000000000) := cos_encl2 _ (3097/1024) (isub (-9975553993/10000000000) (-4940109857/5000000000) (imul_py (-993142441/1000000000) (-9924349297/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-44129583/10000000000) (44129583/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (396698737/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (308796393/2000000000) := sin_encl2 _ (3097/1024) (iadd (396698737/5000000000) (308796393/2000000000) (imul_nn (233654657/2000000000) (584553077/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-374875811/10000000000) (374875811/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9975553993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4940109857/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (396698737/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (308796393/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-836076169/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1593098223/10000000000) := imul_px (-836076169/5000000000) (-1593098223/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (127928339/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (258809993/10000000000) := imul_nn (127928339/10000000000) (258809993/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (652245361/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1017234619/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1026596767/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5826271/16000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-286097237/5000000000) (-86626337/5000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (14212951529/5000000000) (50524693829/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-2508228507/1250000000) (-4779294669/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (486742533/625000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (31234262479/10000000000) := iadd (486742533/625000000) (31234262479/10000000000) (iadd (3481713573/1250000000) (10070288231/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4515079337/5000000000) (14114130339/5000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-2560373/25000000) (-136344883/2500000000) hM hI12 (by norm_num)
  have f3 := icmul (383785017/2500000000) (776429979/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (646981829/1000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (2771726981/1000000000) := isub (646981829/1000000000) (2771726981/1000000000) (isub (4787769103/5000000000) (14626204939/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (47/64) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (84633343/2000000000) (235146423/5000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (1771132873/10000000000) (3590988653/10000000000) hT hi12 (by norm_num)
  have hY := iadd (548574897/2500000000) (4061281499/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2320111369/1000000000) (-5514002321/2500000000) hT hr12 (by norm_num)
  have v2 := imul_py (-72790311/10000000000) (-6796193/2000000000) hM hi12 (by norm_num)
  have hYI := isub (-926685309/400000000) (-21983218973/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-258178711/1250000000) (-1909179687/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-240902709961/1250000000) (-191867371559/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6057067871/1000000000) (1665/256) hT h2s (by norm_num)
  have g1 := imul_nx (152831784341/5000000000) (161130411877/5000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (774870631/10000000000) (420818983/2500000000) hwi hi12 (by norm_num)
  have hZ := iadd (306438439313/10000000000) (161972049843/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-10875522043/10000000000) (-9649504061/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-49878422943/10000000000) (-24545274151/10000000000) hw hi12 (by norm_num)
  have hZI := isub (3417438027/2500000000) (20114459441/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1577056899/2000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (32386724489/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1755635661/1000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (19790101833/5000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1577056899/2000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1755635661/1000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (23/32) (47/64) (111/8) (2812281/16777216) (1577056899/2000000000) (1755635661/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (47/64) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (14177/1024) ≤ t) (h4 : t ≤ (111/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14177/1024) ≤ t ∧ t ≤ (111/8) := ⟨h3, h4⟩
  have hM : (-17/64) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1260553/2097152) := rpow_mid 2 (by norm_num) rp33 rp34 h1 h2
  have hx2r : (4913373789392570739/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (38469668521126287/4000000000000000) := imul_nn (4913373789392570739/512000000000000000) (38469668521126287/4000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3474171/1048576) (3496197/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6807/2048) (11013/1048576) (by norm_num) hx2
  have hc2r : (-4926805567/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4907510349/5000000000) := cos_encl2 _ (6807/2048) (isub (-4926805567/5000000000) (-4907510349/5000000000) (imul_py (-1229323391/1250000000) (-307313897/312500000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-9512003/5000000000) (9512003/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1914615239/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1707933631/10000000000) := sin_encl2 _ (6807/2048) (iadd (-1914615239/10000000000) (-1707933631/10000000000) (imul_py (-1811324387/10000000000) (-1811224483/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-25822713/2500000000) (25822713/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4926805567/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4907510349/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1914615239/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1707933631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2961396951/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5836044867/10000000000) := imul_px (-2961396951/5000000000) (-5836044867/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-287708519/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-126942897/1250000000) := imul_px (-287708519/2500000000) (-126942897/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (2038603049/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4163955133/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-287708519/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-126942897/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7487453/16777216) := rpow_mid 3 (by norm_num) rp35 rp36 h1 h2
  have hx3r : (7787513208217291253/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (121945964042258889/8000000000000000) := imul_nn (7787513208217291253/512000000000000000) (121945964042258889/8000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1385921/524288) (1403455/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (681/256) (8767/524288) (by norm_num) hx3
  have hc3r : (-4470368741/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8784637489/10000000000) := cos_encl2 _ (681/256) (isub (-4470368741/5000000000) (-8784637489/10000000000) (imul_py (-8863307067/10000000000) (-138469811/156250000) pt3.1 hd3.1 (by norm_num)) (imul_px (-15486083/2000000000) (15486083/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (56020883/125000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778737603/10000000000) := sin_encl2 _ (681/256) (iadd (56020883/125000000) (4778737603/10000000000) (imul_nn (1157470107/2500000000) (926105563/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-37052447/2500000000) (37052447/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4470368741/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8784637489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (56020883/125000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4778737603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1995067349/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3853743151/10000000000) := imul_px (-1995067349/5000000000) (-3853743151/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (393213893/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (533172089/2500000000) := imul_nn (393213893/2000000000) (533172089/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (435357/50000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (155105991/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (815235389/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (55857259/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3030765/8388608) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4r : (9826747578791733783/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7693933704220329/400000000000000) := imul_nn (9826747578791733783/512000000000000000) (7693933704220329/400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (179953/524288) (201999/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (373/1024) (11023/524288) (by norm_num) hx4
  have hc4r : (1853383469/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9418786021/10000000000) := cos_encl2 _ (373/1024) (isub (1853383469/2000000000) (9418786021/10000000000) (imul_nn (4670909547/5000000000) (583992767/625000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-74901749/10000000000) (74901749/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3365319217/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1879505707/5000000000) := sin_encl2 _ (373/1024) (iadd (3365319217/10000000000) (1879505707/5000000000) (imul_nn (1780885809/5000000000) (3562559013/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-196452401/10000000000) (196452401/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1853383469/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9418786021/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3365319217/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1879505707/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (327634861/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3402963521/10000000000) := imul_nn (327634861/1000000000) (3402963521/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1189819497/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1358113317/10000000000) := imul_nn (1189819497/10000000000) (1358113317/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (336342001/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3713175503/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1002527443/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2475258497/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5145339/16777216) := rpow_mid 5 (by norm_num) rp39 rp40 h1 h2
  have hx5r : (22817001284565008559/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (17864760828028389/800000000000000) := imul_nn (22817001284565008559/1024000000000000000) (17864760828028389/800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (224963/65536) (228157/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (885/256) (1597/65536) (by norm_num) hx5
  have hc5r : (-598887663/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714091439/5000000000) := cos_encl2 _ (885/256) (isub (-598887663/625000000) (-4714091439/5000000000) (imul_py (-9506604031/10000000000) (-1900756291/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-75598577/10000000000) (75598577/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3333994221/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-143487691/500000000) := sin_encl2 _ (885/256) (iadd (-3333994221/10000000000) (-143487691/500000000) (imul_py (-3102334573/10000000000) (-775353367/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-1809841/78125000) (1809841/78125000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-598887663/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4714091439/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3333994221/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-143487691/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-146936419/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-112787309/400000000) := imul_px (-146936419/500000000) (-112787309/400000000) hp5 hc5 (by norm_num)
  have hi5 : (-1022489697/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-858256079/10000000000) := imul_px (-1022489697/10000000000) (-858256079/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (42469163/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (446746389/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (982565189/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (808501209/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (4500547/16777216) := rpow_mid 6 (by norm_num) rp41 rp42 h1 h2
  have hx6r : (25401773995232894417/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (39777060216882579/1600000000000000) := imul_nn (25401773995232894417/1024000000000000000) (39777060216882579/1600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6246013/1048576) (6303107/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12255/2048) (28547/1048576) (by norm_num) hx6
  have hc6r : (9471622653/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4817853463/5000000000) := cos_encl2 _ (12255/2048) (isub (9471622653/10000000000) (4817853463/5000000000) (imul_nn (382075769/400000000) (4777717677/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-20067893/2500000000) (20067893/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3208642839/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2687265481/10000000000) := sin_encl2 _ (12255/2048) (iadd (-3208642839/10000000000) (-2687265481/10000000000) (imul_py (-5897001/20000000) (-147370391/500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-260142339/10000000000) (260142339/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9471622653/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4817853463/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3208642839/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2687265481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (617661729/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2584812159/10000000000) := imul_nn (617661729/2500000000) (2584812159/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-860729689/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-140193173/2000000000) := imul_px (-860729689/10000000000) (-140193173/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1447669273/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3478304937/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (243671/20000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (916036553/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4018845/16777216) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7r : (27587168183143931083/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (53999006636309661/2000000000000000) := imul_nn (27587168183143931083/1024000000000000000) (53999006636309661/2000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (473917/262144) (489411/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3763/2048) (7747/262144) (by norm_num) hx7
  have hc7r : (-1459836373/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-234835449/1000000000) := cos_encl2 _ (3763/2048) (isub (-1459836373/5000000000) (-234835449/1000000000) (imul_py (-2634588847/10000000000) (-2633438389/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-285083899/10000000000) (285083899/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (956463521/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9724564839/10000000000) := sin_encl2 _ (3763/2048) (iadd (956463521/1000000000) (9724564839/10000000000) (imul_nn (9642493791/10000000000) (4823353129/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-77858581/10000000000) (77858581/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1459836373/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-234835449/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (956463521/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9724564839/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-699383749/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-272841139/5000000000) := imul_px (-699383749/10000000000) (-272841139/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2222514511/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (465888009/2000000000) := imul_nn (2222514511/10000000000) (465888009/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (2195954797/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2932622659/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2344350011/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1622738299/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (56929/262144) := rpow_mid 8 (by norm_num) rp45 rp46 h1 h2
  have hx8r : (29480242736381779477/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (230818011126560697/8000000000000000) := imul_nn (29480242736381779477/1024000000000000000) (230818011126560697/8000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3834077/1048576) (3900195/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7553/2048) (33059/1048576) (by norm_num) hx8
  have hc8r : (-4353924931/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2093990653/2500000000) := cos_encl2 _ (7553/2048) (isub (-4353924931/5000000000) (-2093990653/2500000000) (imul_py (-2136007349/2500000000) (-4269891539/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-81910233/5000000000) (81910233/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2732741149/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2462077883/5000000000) := sin_encl2 _ (7553/2048) (iadd (-2732741149/5000000000) (-2462077883/5000000000) (imul_py (-2598055123/5000000000) (-2596763909/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-67343013/2500000000) (67343013/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4353924931/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2093990653/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2732741149/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2462077883/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-945528383/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-220103517/1250000000) := imul_px (-945528383/5000000000) (-220103517/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-296730463/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1035175587/10000000000) := imul_px (-296730463/2500000000) (-1035175587/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (304898031/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1171794523/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1157428159/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2210301011/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3341553/16777216) := rpow_mid 9 (by norm_num) rp47 rp48 h1 h2
  have hx9r : (7787513208220580317/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (243891928084419321/8000000000000000) := imul_nn (7787513208220580317/256000000000000000) (243891928084419321/8000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1385921/262144) (1403455/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (681/128) (8767/262144) (by norm_num) hx9
  have hc9r : (5433932479/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5986158251/10000000000) := cos_encl2 _ (681/128) (isub (5433932479/10000000000) (5986158251/10000000000) (imul_nn (5708448297/10000000000) (5711642433/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-137257909/5000000000) (137257909/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4199687507/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4006375283/5000000000) := sin_encl2 _ (681/128) (iadd (-4199687507/5000000000) (-4006375283/5000000000) (imul_py (-410417899/500000000) (-20509419/25000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-95508517/5000000000) (95508517/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5433932479/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5986158251/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4199687507/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4006375283/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (104575991/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (298068897/2500000000) := imul_nn (104575991/1000000000) (298068897/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1672920989/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-96378329/625000000) := imul_px (-1672920989/10000000000) (-96378329/625000000) hp9 hs9 (by norm_num)
  have hS9 : (1350657941/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2364070111/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-51549283/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (668247747/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3092753/16777216) := rpow_mid 10 (by norm_num) rp49 rp50 h1 h2
  have hx10r : (3264374886336332047/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (127793472661219059/4000000000000000) := imul_nn (3264374886336332047/102400000000000000) (127793472661219059/4000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (485143/1048576) (558313/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1019/2048) (36585/1048576) (by norm_num) hx10
  have hc10r : (8615631179/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2238507139/2500000000) := cos_encl2 _ (1019/2048) (isub (8615631179/10000000000) (2238507139/2500000000) (imul_nn (2195538889/2500000000) (8787504179/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-166524377/10000000000) (166524377/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1115828293/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2539706661/5000000000) := sin_encl2 _ (1019/2048) (iadd (1115828293/2500000000) (2539706661/5000000000) (imul_nn (476991073/1000000000) (1193203941/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-153298779/5000000000) (153298779/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8615631179/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2238507139/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1115828293/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2539706661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (766049263/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (412651877/2500000000) := imul_nn (766049263/5000000000) (412651877/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (198425263/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (468175733/5000000000) := imul_nn (198425263/2500000000) (468175733/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2882756467/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4014677619/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (139104111/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1604599213/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2883683/16777216) := rpow_mid 11 (by norm_num) rp51 rp52 h1 h2
  have hx11r : (16997480641224610909/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (266166375280718193/8000000000000000) := imul_nn (16997480641224610909/512000000000000000) (266166375280718193/8000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (467099/262144) (486245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (931/512) (9573/262144) (by norm_num) hx11
  have hc11r : (-4381981/15625000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-418947787/2000000000) := cos_encl2 _ (931/512) (isub (-4381981/15625000) (-418947787/2000000000) (imul_py (-2450420341/10000000000) (-1224393217/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-354047499/10000000000) (354047499/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (74993557/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2446152311/2500000000) := sin_encl2 _ (931/512) (iadd (74993557/78125000) (2446152311/2500000000) (imul_nn (605541249/625000000) (2423781139/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-5592793/625000000) (5592793/625000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4381981/15625000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-418947787/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (74993557/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2446152311/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-482034459/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-346804743/10000000000) := imul_px (-482034459/10000000000) (-346804743/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (317847677/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (420446863/2500000000) := imul_nn (317847677/2000000000) (420446863/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (300090251/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (916968219/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1867446607/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (657277333/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-974278733/10000000000) (-300090251/5000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (25854287643/10000000000) (45598614977/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-5302379049/10000000000) (-3814852173/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (19577629861/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (20591791151/5000000000) := iadd (19577629861/10000000000) (20591791151/5000000000) (iadd (2488000891/1000000000) (1799937379/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (33237339753/10000000000) (10178347231/2000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-436473229/5000000000) (-466861651/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (3496324447/2000000000) (4624915493/2500000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (1900567429/1250000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (17141530189/5000000000) := isub (1900567429/1250000000) (17141530189/5000000000) (isub (8426050351/2500000000) (51764682613/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (47/64) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (15/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (17340237/2000000000) (32010101/2500000000) hM hr11 (by norm_num)
  have u2 := imul_nn (11001285441/5000000000) (23334800897/10000000000) hT hi11 (by norm_num)
  have hY := iadd (22089272067/10000000000) (23462841301/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6688228119/10000000000) (-4801416837/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-55840599/1250000000) (-99327399/2500000000) hM hi11 (by norm_num)
  have hYI := isub (-6290918523/10000000000) (-870938409/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-51/256) (-47/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-49335/256) (-1918600473403/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (64897155761/10000000000) (111/16) hT h2s (by norm_num)
  have g1 := imul_nx (66537974409/10000000000) (92895195449/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (10313705101/10000000000) (11667400449/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (7685167951/1000000000) (52281297949/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-167205703/500000000) (-1125332071/5000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-324105406033/10000000000) (-304911351781/10000000000) hw hi11 (by norm_num)
  have hZI := isub (301567237721/10000000000) (321854741891/10000000000) g3 g4 (by norm_num)
  have hPR2 : (8428418903/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (7732771787/2500000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (19666485739/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (1993340657/500000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8428418903/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (19666485739/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (47/64) (3/4) (111/8) (2883683/16777216) (8428418903/10000000000) (19666485739/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (857/64) ≤ t) (h4 : t ≤ (6887/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (857/64) ≤ t ∧ t ≤ (6887/512) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp54 rp55 h1 h2
  have hx2r : (297013566869537499/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2386852316261231879/256000000000000000) := imul_nn (297013566869537499/32000000000000000) (2386852316261231879/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1572071/524288) (1594137/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (773/256) (11033/524288) (by norm_num) hx2
  have hc2r : (-995122011/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-989777719/1000000000) := cos_encl2 _ (773/256) (isub (-995122011/1000000000) (-989777719/1000000000) (imul_py (-1985119503/2000000000) (-1984679957/2000000000) pt53.1 hd2.1 (by norm_num)) (imul_px (-5124519/2000000000) (5124519/2000000000) pt53.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (504221821/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (713228687/5000000000) := sin_encl2 _ (773/256) (iadd (504221821/5000000000) (713228687/5000000000) (imul_nn (304328927/2500000000) (304396327/2500000000) pt53.2 hd2.1 (by norm_num)) (imul_nx (-104436033/5000000000) (104436033/5000000000) pt53.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-995122011/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-989777719/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (504221821/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (713228687/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-591703247/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-17611677/31250000) := imul_px (-591703247/1000000000) (-17611677/31250000) hp2 hc2 (by norm_num)
  have hi2 : (574201931/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (424088429/5000000000) := imul_nn (574201931/10000000000) (424088429/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (408296753/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (13638323/31250000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (574201931/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (424088429/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3r : (470755365693885773/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7566142832063396113/512000000000000000) := imul_nn (470755365693885773/32000000000000000) (7566142832063396113/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2248915/1048576) (2319149/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4461/2048) (35117/1048576) (by norm_num) hx3
  have hc3r : (-5982555077/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-678670671/1250000000) := cos_encl2 _ (4461/2048) (isub (-5982555077/10000000000) (-678670671/1250000000) (imul_py (-1426890153/2500000000) (-5704359833/10000000000) pt56.1 hd3.1 (by norm_num)) (imul_px (-54998893/2000000000) (54998893/2000000000) pt56.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (8015444691/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1050292997/1250000000) := sin_encl2 _ (4461/2048) (iadd (8015444691/10000000000) (1050292997/1250000000) (imul_nn (8206591929/10000000000) (4105598369/5000000000) pt56.2 hd3.1 (by norm_num)) (imul_nx (-95573619/5000000000) (95573619/5000000000) pt56.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-5982555077/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-678670671/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (8015444691/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1050292997/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1312248021/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2223759749/10000000000) := imul_px (-1312248021/5000000000) (-2223759749/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (820741563/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (460754607/1250000000) := imul_nn (820741563/2500000000) (460754607/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (22788617/156250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2140503611/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3857168183/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2267106857/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp60 rp61 h1 h2
  have hx4r : (594027133739473503/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (477370463251940593/25600000000000000) := imul_nn (594027133739473503/32000000000000000) (477370463251940593/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6288285/1048576) (6376547/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (773/128) (44131/1048576) (by norm_num) hx4
  have hc4r : (9593177869/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9805222723/10000000000) := cos_encl2 _ (773/128) (isub (9593177869/10000000000) (9805222723/10000000000) (imul_nn (2423725847/2500000000) (2425874301/2500000000) pt59.1 hd4.1 (by norm_num)) (imul_nx (-101725519/10000000000) (101725519/10000000000) pt59.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2825439559/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2006524481/10000000000) := sin_encl2 _ (773/128) (iadd (-2825439559/10000000000) (-2006524481/10000000000) (imul_py (-2417052341/10000000000) (-2414911699/10000000000) pt59.2 hd4.1 (by norm_num)) (imul_px (-204193609/5000000000) (204193609/5000000000) pt59.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9593177869/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9805222723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2825439559/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2006524481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (622040359/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1733335571/5000000000) := imul_nn (622040359/2000000000) (1733335571/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-49947207/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-650534799/10000000000) := imul_px (-49947207/500000000) (-650534799/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4568673283/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5607174753/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2858224043/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (776735783/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp63 rp64 h1 h2
  have hx5r : (1379288290955224119/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1108419890293977613/51200000000000000) := imul_nn (1379288290955224119/64000000000000000) (1108419890293977613/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (708235/262144) (733813/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (5633/2048) (12789/262144) (by norm_num) hx5
  have hc5r : (-1178857977/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9047906881/10000000000) := cos_encl2 _ (5633/2048) (isub (-1178857977/1250000000) (-9047906881/10000000000) (imul_py (-1155610783/1250000000) (-9233884433/10000000000) pt62.1 hd5.1 (by norm_num)) (imul_px (-11623597/625000000) (11623597/625000000) pt62.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (839134293/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4263118803/10000000000) := sin_encl2 _ (5633/2048) (iadd (839134293/2500000000) (4263118803/10000000000) (imul_nn (475944963/1250000000) (3812096271/10000000000) pt62.2 hd5.1 (by norm_num)) (imul_nx (-112755633/2500000000) (112755633/2500000000) pt62.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1178857977/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9047906881/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (839134293/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4263118803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-705121831/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1223502111/5000000000) := imul_px (-705121831/2500000000) (-1223502111/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (113471833/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (254994087/2000000000) := imul_nn (113471833/1250000000) (254994087/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (1748185959/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3160170531/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3765998707/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (103172987/200000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp66 rp67 h1 h2
  have hx6r : (1535537865127642697/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2467969492915948843/102400000000000000) := imul_nn (1535537865127642697/64000000000000000) (2467969492915948843/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1348159/262144) (1376705/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (2661/512) (14273/262144) (by norm_num) hx6
  have hc6r : (4172371701/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1285676021/2500000000) := cos_encl2 _ (2661/512) (isub (4172371701/10000000000) (1285676021/2500000000) (imul_nn (14544011/31250000) (932198453/2000000000) pt65.1 hd6.1 (by norm_num)) (imul_nx (-481711819/10000000000) (481711819/10000000000) pt65.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-72808819/80000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4290216367/5000000000) := sin_encl2 _ (2661/512) (iadd (-72808819/80000000) (-4290216367/5000000000) (imul_py (-8847324517/10000000000) (-276069081/312500000) pt65.2 hd6.1 (by norm_num)) (imul_px (-126888929/5000000000) (126888929/5000000000) pt65.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4172371701/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1285676021/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-72808819/80000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4290216367/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (973049363/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (41920683/312500000) := imul_nn (973049363/10000000000) (41920683/312500000) hp6 hc6 (by norm_num)
  have hi6 : (-1187000213/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2001064431/10000000000) := imul_px (-1187000213/5000000000) (-2001064431/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1360617661/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4501632387/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1391998281/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3157584919/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp69 rp70 h1 h2
  have hx7r : (1667644997739602803/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3350370799137519237/128000000000000000) := imul_nn (1667644997739602803/64000000000000000) (3350370799137519237/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (484329/524288) (546327/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2013/2048) (30999/524288) (by norm_num) hx7
  have hc7r : (252217181/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1207605711/2000000000) := cos_encl2 _ (2013/2048) (isub (252217181/500000000) (1207605711/2000000000) (imul_nn (5536339031/10000000000) (693254143/1250000000) pt68.1 hd7.1 (by norm_num)) (imul_px (-491995411/10000000000) (491995411/10000000000) pt68.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (3989344851/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1729812589/2000000000) := sin_encl2 _ (2013/2048) (iadd (3989344851/5000000000) (1729812589/2000000000) (imul_nn (1661320781/2000000000) (4160574371/5000000000) pt68.2 hd7.1 (by norm_num)) (imul_px (-327914203/10000000000) (327914203/10000000000) pt68.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (252217181/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1207605711/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (3989344851/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1729812589/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (259479009/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1403046013/10000000000) := imul_nn (259479009/2500000000) (1403046013/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1641682369/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (401953491/2000000000) := imul_nn (1641682369/10000000000) (401953491/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1879575679/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (461303/781250) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (60673613/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2583676187/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-461303/3125000) (-704840879/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (40622879953/10000000000) (34753472461/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (1816353063/2500000000) (9821322091/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (9282424521/2000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (39311713067/5000000000) := iadd (9282424521/2000000000) (39311713067/5000000000) (iadd (39146710353/10000000000) (68802104043/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (50337386153/10000000000) (3176993761/400000000) hT hS7 (by norm_num)
  have f2 := imul_py (-645919047/5000000000) (-568815121/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (11491776583/10000000000) (2813674437/2000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (36837829089/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (1081639149/156250000) := isub (36837829089/10000000000) (1081639149/156250000) (isub (25453100637/5000000000) (80716682119/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-10961297/312500000) (-24326157/1250000000) hM hr7 (by norm_num)
  have u2 := imul_nn (5495788243/2500000000) (13516863733/5000000000) hT hi7 (by norm_num)
  have hY := iadd (5408097867/2500000000) (2683911821/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (13898344419/10000000000) (1887261307/1000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-62805233/1250000000) (-76953861/2500000000) hM hi7 (by norm_num)
  have hYI := isub (14206159863/10000000000) (9687527467/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-13/64) (-9/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-452842874527/2500000000) (-897247314453/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (857/128) (84069824219/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-254143755849/10000000000) (-37250695037/2000000000) hw hr7 (by norm_num)
  have g2 := imul_nn (5495788243/5000000000) (16896079667/10000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-243152179363/10000000000) (-84678697759/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (6949172209/10000000000) (11795383169/10000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-182021774291/5000000000) (-147299509677/5000000000) hw hi7 (by norm_num)
  have hZI := isub (301548191563/10000000000) (375838931751/10000000000) g3 g4 (by norm_num)
  have hPR2 : (15048947349/5000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (6579107093/1000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6148032209/2000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (66596098603/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15048947349/5000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6148032209/2000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (3/4) (13/16) (6887/512) (974623/4194304) (15048947349/5000000000) (6148032209/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (6887/512) ≤ t) (h4 : t ≤ (3459/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6887/512) ≤ t ∧ t ≤ (3459/256) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp54 rp55 h1 h2
  have hx2r : (2386852316254964709/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1198798048779962403/128000000000000000) := imul_nn (2386852316254964709/256000000000000000) (1198798048779962403/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3188149/1048576) (3232331/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3135/1024) (22091/1048576) (by norm_num) hx2
  have hc2r : (-4992406193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1243612369/1250000000) := cos_encl2 _ (3135/1024) (isub (-4992406193/5000000000) (-1243612369/1250000000) (imul_py (-4983980863/5000000000) (-2491437403/2500000000) pt71.1 hd2.1 (by norm_num)) (imul_px (-842533/500000000) (842533/500000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (294829079/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1009838109/10000000000) := sin_encl2 _ (3135/1024) (iadd (294829079/5000000000) (1009838109/10000000000) (imul_nn (399829691/5000000000) (159967377/2000000000) pt71.2 hd2.1 (by norm_num)) (imul_nx (-26250153/1250000000) (26250153/1250000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4992406193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1243612369/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (294829079/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1009838109/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2968503281/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5664845073/10000000000) := imul_px (-2968503281/5000000000) (-5664845073/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (167873959/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (300226747/5000000000) := imul_nn (167873959/5000000000) (300226747/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2031496719/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4335154927/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (167873959/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (300226747/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3r : (3783071416025427443/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3800099906506067541/256000000000000000) := imul_nn (3783071416025427443/256000000000000000) (3800099906506067541/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (289833/131072) (298583/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (4597/2048) (4375/131072) (by norm_num) hx3
  have hc3r : (-6500687163/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373471649/625000000) := cos_encl2 _ (4597/2048) (isub (-6500687163/10000000000) (-373471649/625000000) (imul_py (-3119927389/5000000000) (-6236378769/10000000000) pt72.1 hd3.1 (by norm_num)) (imul_px (-52166477/2000000000) (52166477/2000000000) pt72.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3800864317/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4011318497/5000000000) := sin_encl2 _ (4597/2048) (iadd (3800864317/5000000000) (4011318497/5000000000) (imul_nn (3905003129/5000000000) (781435937/1000000000) pt72.2 hd3.1 (by norm_num)) (imul_nx (-26034703/1250000000) (26034703/1250000000) pt72.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6500687163/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-373471649/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3800864317/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4011318497/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2851796183/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1223732299/5000000000) := imul_px (-2851796183/10000000000) (-1223732299/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (389189551/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (439932829/1250000000) := imul_nn (389189551/1250000000) (439932829/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (242239451/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1887690329/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1724632163/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2059958063/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp60 rp61 h1 h2
  have hx4r : (4773704632513131873/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (239759609755838901/12800000000000000) := imul_nn (4773704632513131873/256000000000000000) (239759609755838901/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3188149/524288) (3232331/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (3135/512) (22091/524288) (by norm_num) hx4
  have hc4r : (9796102187/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4969619441/5000000000) := cos_encl2 _ (3135/512) (isub (9796102187/10000000000) (4969619441/5000000000) (imul_nn (9863288877/10000000000) (308501631/312500000) pt73.1 hd4.1 (by norm_num)) (imul_nx (-6718669/1000000000) (6718669/1000000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-125656873/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1177171951/10000000000) := sin_encl2 _ (3135/512) (iadd (-125656873/625000000) (-1177171951/10000000000) (imul_py (-398637173/2500000000) (-1593133227/10000000000) pt73.2 hd4.1 (by norm_num)) (imul_px (-103990319/2500000000) (103990319/2500000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9796102187/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4969619441/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-125656873/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1177171951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1587995919/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (878513257/2500000000) := imul_nn (1587995919/5000000000) (878513257/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-88852863/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-381650623/10000000000) := imul_px (-88852863/1250000000) (-381650623/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4387189093/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5401743357/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1369220711/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3738265503/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp63 rp64 h1 h2
  have hx5r : (11084198902927221129/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (556704573911263041/25600000000000000) := imul_nn (11084198902927221129/512000000000000000) (556704573911263041/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2935245/1048576) (3037747/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5833/2048) (51251/1048576) (by norm_num) hx5
  have hc5r : (-9713900141/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9419709431/10000000000) := cos_encl2 _ (5833/2048) (isub (-9713900141/10000000000) (-9419709431/10000000000) (imul_py (-9572521827/10000000000) (-1912217549/2000000000) pt74.1 hd5.1 (by norm_num)) (imul_px (-70689157/5000000000) (70689157/5000000000) pt74.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1210608837/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3360420483/10000000000) := sin_encl2 _ (5833/2048) (iadd (1210608837/5000000000) (3360420483/10000000000) (imul_nn (2889091549/10000000000) (180784163/625000000) pt74.2 hd5.1 (by norm_num)) (imul_nx (-3742991/80000000) (3742991/80000000) pt74.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9713900141/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9419709431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1210608837/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3360420483/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-726283741/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-636889533/2500000000) := imul_px (-726283741/2500000000) (-636889533/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (163704433/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (251250139/2500000000) := imul_nn (163704433/2500000000) (251250139/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (1482054129/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (114167409/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1696629577/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4743266059/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp66 rp67 h1 h2
  have hx6r : (12339847464567182327/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1239539200812584151/51200000000000000) := imul_nn (12339847464567182327/512000000000000000) (1239539200812584151/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5506813/1048576) (5620995/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (10867/2048) (57091/1048576) (by norm_num) hx6
  have hc6r : (256763841/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6046114679/10000000000) := cos_encl2 _ (10867/2048) (isub (256763841/500000000) (6046114679/10000000000) (imul_nn (349159339/625000000) (223793683/400000000) pt75.1 hd6.1 (by norm_num)) (imul_nx (-112818151/2500000000) (112818151/2500000000) pt75.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2148257029/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7971507061/10000000000) := sin_encl2 _ (10867/2048) (iadd (-2148257029/2500000000) (-7971507061/10000000000) (imul_py (-8288410111/10000000000) (-4138062533/5000000000) pt75.2 hd6.1 (by norm_num)) (imul_px (-60923601/2000000000) (60923601/2000000000) pt75.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (256763841/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6046114679/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2148257029/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7971507061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (598805451/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1577114313/10000000000) := imul_nn (598805451/5000000000) (1577114313/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2241470491/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-929527667/5000000000) := imul_px (-2241470491/10000000000) (-929527667/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2679665031/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2215649769/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1151788663/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (115368429/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp69 rp70 h1 h2
  have hx7r : (13401483196537508173/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1682725801396352409/64000000000000000) := imul_nn (13401483196537508173/512000000000000000) (1682725801396352409/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1092645/1048576) (1216475/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2255/2048) (61915/1048576) (by norm_num) hx7
  have hc7r : (3991978071/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (631612679/1250000000) := cos_encl2 _ (2255/2048) (isub (3991978071/10000000000) (631612679/1250000000) (imul_nn (225924721/500000000) (4526385083/10000000000) pt76.1 hd7.1 (by norm_num)) (imul_px (-526516349/10000000000) (526516349/10000000000) pt76.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (345365129/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9184209381/10000000000) := sin_encl2 _ (2255/2048) (iadd (345365129/400000000) (9184209381/10000000000) (imul_nn (8901396533/10000000000) (8916941073/10000000000) pt76.2 hd7.1 (by norm_num)) (imul_px (-66817077/2500000000) (66817077/2500000000) pt76.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3991978071/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (631612679/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (345365129/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9184209381/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (51336437/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1174133767/10000000000) := imul_nn (51336437/625000000) (1174133767/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (888272173/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1067059243/5000000000) := imul_nn (888272173/5000000000) (1067059243/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (3501048023/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1121086661/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2928333009/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5018329211/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp78 rp79 h1 h2
  have hx8r : (14321113897542591187/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7192788292673634693/256000000000000000) := imul_nn (14321113897542591187/512000000000000000) (7192788292673634693/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2976049/1048576) (3108559/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2971/1024) (66255/1048576) (by norm_num) hx8
  have hc8r : (-2465793997/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2385780551/2500000000) := cos_encl2 _ (2971/1024) (isub (-2465793997/2500000000) (-2385780551/2500000000) (imul_py (-9712843563/10000000000) (-9693454629/10000000000) pt77.1 hd8.1 (by norm_num)) (imul_px (-6013297/400000000) (6013297/400000000) pt77.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (176075407/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2992928983/10000000000) := sin_encl2 _ (2971/1024) (iadd (176075407/1000000000) (2992928983/10000000000) (imul_nn (2374466811/10000000000) (1189608121/5000000000) pt77.2 hd8.1 (by norm_num)) (imul_nx (-613712741/10000000000) (613712741/10000000000) pt77.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2465793997/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2385780551/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (176075407/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2992928983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2073478981/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-352337979/2000000000) := imul_px (-2073478981/10000000000) (-352337979/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (6500813/200000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (314593157/5000000000) := imul_nn (6500813/200000000) (314593157/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (713784521/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (384374341/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3253373659/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (225900621/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-960935853/10000000000) (-53533839/2000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (2188084413/500000000) (76307641411/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-2073478981/1250000000) (-352337979/250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (26212920559/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (967913329/156250000) := iadd (26212920559/10000000000) (967913329/156250000) (iadd (42800752407/10000000000) (9504996527/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19202476547/10000000000) (202873359/39062500) hT hS8 (by norm_num)
  have f2 := imul_py (-705939441/5000000000) (-610007561/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (6500813/25000000) (314593157/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (3694748399/2500000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (25373566793/5000000000) := isub (3694748399/2500000000) (25373566793/5000000000) (isub (4953121027/2500000000) (26673729393/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (66063371/2000000000) (259184873/5000000000) hM hr8 (by norm_num)
  have u2 := imul_nn (4372177649/10000000000) (8501388517/10000000000) hT hi8 (by norm_num)
  have hY := iadd (587811813/1250000000) (9019758263/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-14008132413/5000000000) (-740524799/312500000) hT hr8 (by norm_num)
  have v2 := imul_py (-157296579/10000000000) (-60945121/10000000000) hM hi8 (by norm_num)
  have hYI := isub (-5591063941/2000000000) (-23539496989/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-13/64) (-9/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-57115521431/312500000) (-1810746498107/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6887/1024) (21112060547/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (79749345203/2500000000) (94742266541/2500000000) hw hr8 (by norm_num)
  have g2 := imul_nn (273261103/1250000000) (5313367823/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (80295867409/2500000000) (384282433987/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4377541379/2500000000) (-740524799/625000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-22999234817/2000000000) (-3678538867/625000000) hw hi8 (by norm_num)
  have hZI := isub (10336614089/2500000000) (103147777301/10000000000) g3 g4 (by norm_num)
  have hPR2 : (25048702569/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (2543925913/400000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (26979434343/10000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (65799249453/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (25048702569/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (26979434343/10000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (3/4) (13/16) (3459/256) (1763489/8388608) (25048702569/10000000000) (26979434343/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (857/64) ≤ t) (h4 : t ≤ (3459/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (857/64) ≤ t ∧ t ≤ (3459/256) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp81 rp82 h1 h2
  have hx2r : (297013566869537499/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1198798048779962403/128000000000000000) := imul_nn (297013566869537499/32000000000000000) (1198798048779962403/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1572071/524288) (1616153/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6227/2048) (22041/524288) (by norm_num) hx2
  have hc2r : (-4995693953/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4948882687/5000000000) := cos_encl2 _ (6227/2048) (isub (-4995693953/5000000000) (-4948882687/5000000000) (imul_py (-1243621559/1250000000) (-1242522601/1250000000) pt80.1 hd2.1 (by norm_num)) (imul_px (-21207717/5000000000) (21207717/5000000000) pt80.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (589788383/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (713593499/5000000000) := sin_encl2 _ (6227/2048) (iadd (589788383/10000000000) (713593499/5000000000) (imul_nn (201608381/2000000000) (252233369/2500000000) pt80.2 hd2.1 (by norm_num)) (imul_nx (-209126761/5000000000) (209126761/5000000000) pt80.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4995693953/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4948882687/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (589788383/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (713593499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2844520507/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5396793133/10000000000) := imul_px (-2844520507/5000000000) (-5396793133/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (160792147/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (12697381/156250000) := imul_nn (160792147/5000000000) (12697381/156250000) hp2 hs2 (by norm_num)
  have hS2 : (2155479493/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4603206867/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (160792147/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (12697381/156250000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp84 rp85 h1 h2
  have hx3r : (470755365693885773/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3800099906506067541/256000000000000000) := imul_nn (470755365693885773/32000000000000000) (3800099906506067541/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2248915/1048576) (2388781/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4529/2048) (69933/1048576) (by norm_num) hx3
  have hc3r : (-3255847713/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1085803169/2000000000) := cos_encl2 _ (4529/2048) (isub (-3255847713/5000000000) (-1085803169/2000000000) (imul_py (-2988501029/5000000000) (-5963709213/10000000000) pt83.1 hd3.1 (by norm_num)) (imul_px (-66836671/1250000000) (66836671/1250000000) pt83.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7600740653/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1683164589/2000000000) := sin_encl2 _ (4529/2048) (iadd (7600740653/10000000000) (1683164589/2000000000) (imul_nn (7999366681/10000000000) (8017196917/10000000000) pt83.2 hd3.1 (by norm_num)) (imul_nx (-99656507/2500000000) (99656507/2500000000) pt83.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-3255847713/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1085803169/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7600740653/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1683164589/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-666765623/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-259507467/1250000000) := imul_px (-666765623/2500000000) (-259507467/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1453264467/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3446955707/10000000000) := imul_nn (1453264467/5000000000) (3446955707/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (821948247/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2527147131/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (807028307/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4259588091/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp87 rp88 h1 h2
  have hx4r : (594027133739473503/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (239759609755838901/12800000000000000) := imul_nn (594027133739473503/32000000000000000) (239759609755838901/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6288285/1048576) (6464611/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (6227/1024) (88163/1048576) (by norm_num) hx4
  have hc4r : (9592989967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9965204727/10000000000) := cos_encl2 _ (6227/1024) (isub (9592989967/10000000000) (9965204727/10000000000) (imul_nn (1952356809/2000000000) (9796410649/10000000000) pt86.1 hd4.1 (by norm_num)) (imul_nx (-84397039/5000000000) (84397039/5000000000) pt86.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2831240617/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1176803931/10000000000) := sin_encl2 _ (6227/1024) (iadd (-2831240617/10000000000) (-1176803931/10000000000) (imul_py (-80302811/400000000) (-2000474273/10000000000) pt86.2 hd4.1 (by norm_num)) (imul_px (-411835171/5000000000) (411835171/5000000000) pt86.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9592989967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9965204727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2831240617/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1176803931/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1426005873/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3230819501/10000000000) := imul_nn (1426005873/5000000000) (3230819501/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-57369791/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1399463/40000000) := imul_px (-57369791/625000000) (-1399463/40000000) hp4 hs4 (by norm_num)
  have hS4 : (56198853/125000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (719745829/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (577549143/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3909722341/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp90 rp91 h1 h2
  have hx5r : (1379288290955224119/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (556704573911263041/25600000000000000) := imul_nn (1379288290955224119/64000000000000000) (556704573911263041/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2833065/1048576) (3037527/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5733/2048) (102231/1048576) (by norm_num) hx5
  have hc5r : (-9747156097/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4523968403/5000000000) := cos_encl2 _ (5733/2048) (isub (-9747156097/10000000000) (-4523968403/5000000000) (imul_py (-588745703/625000000) (-1875032331/2000000000) pt89.1 hd5.1 (by norm_num)) (imul_px (-327224849/10000000000) (327224849/10000000000) pt89.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1210986671/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2137359317/5000000000) := sin_encl2 _ (5733/2048) (iadd (1210986671/5000000000) (2137359317/5000000000) (imul_nn (835092571/2500000000) (839080423/2500000000) pt89.2 hd5.1 (by norm_num)) (imul_nx (-459198471/5000000000) (459198471/5000000000) pt89.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9747156097/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4523968403/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1210986671/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2137359317/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2636118909/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2212842731/10000000000) := imul_px (-2636118909/10000000000) (-2212842731/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (592339029/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1156097893/10000000000) := imul_nn (592339029/10000000000) (1156097893/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1859789331/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3545123901/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2902535601/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2532910117/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp93 rp94 h1 h2
  have hx6r : (1535537865127642697/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1239539200812584151/51200000000000000) := imul_nn (1535537865127642697/64000000000000000) (1239539200812584151/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2696529/524288) (2810543/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (2689/512) (57007/524288) (by norm_num) hx6
  have hc6r : (4174401501/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1517617587/2500000000) := cos_encl2 _ (2689/512) (isub (4174401501/10000000000) (1517617587/2500000000) (imul_nn (510725079/1000000000) (5137621059/10000000000) pt92.1 hd6.1 (by norm_num)) (imul_nx (-932849289/10000000000) (932849289/10000000000) pt92.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9137951851/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7969986537/10000000000) := sin_encl2 _ (2689/512) (iadd (-9137951851/10000000000) (-7969986537/10000000000) (imul_py (-8579326889/10000000000) (-8528611499/10000000000) pt92.2 hd6.1 (by norm_num)) (imul_px (-279312481/5000000000) (279312481/5000000000) pt92.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4174401501/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1517617587/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9137951851/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7969986537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (870385221/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (707855781/5000000000) := imul_nn (870385221/10000000000) (707855781/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-5327719/25000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1661785167/10000000000) := imul_px (-5327719/25000000) (-1661785167/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (341271819/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4960835463/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (771448001/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3404035067/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp96 rp97 h1 h2
  have hx7r : (1667644997739602803/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1682725801396352409/64000000000000000) := imul_nn (1667644997739602803/64000000000000000) (1682725801396352409/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (242255/262144) (304049/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1067/1024) (30897/262144) (by norm_num) hx7
  have hc7r : (1996165307/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (37891571/62500000) := cos_encl2 _ (1067/1024) (isub (1996165307/5000000000) (37891571/62500000) (imul_nn (156561567/312500000) (504501183/1000000000) pt95.1 hd7.1 (by norm_num)) (imul_px (-101763953/1000000000) (101763953/1000000000) pt95.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1994880103/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2307182183/2500000000) := sin_encl2 _ (1067/1024) (iadd (1994880103/2500000000) (2307182183/2500000000) (imul_nn (1714827827/2000000000) (8634110009/10000000000) pt95.2 hd7.1 (by norm_num)) (imul_px (-594618723/10000000000) (594618723/10000000000) pt95.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1996165307/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (37891571/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1994880103/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2307182183/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (5682709/78125000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1247443207/10000000000) := imul_nn (5682709/78125000) (1247443207/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1453836869/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (949445571/5000000000) := imul_nn (1453836869/10000000000) (949445571/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (432195163/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (620827867/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (222528487/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5302926209/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 8 (by norm_num) rp99 rp100 h1 h2
  have hx8r : (1782081401218818157/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7192788292673634693/256000000000000000) := imul_nn (1782081401218818157/64000000000000000) (7192788292673634693/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2844029/1048576) (3108483/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5813/2048) (132227/1048576) (by norm_num) hx8
  have hc8r : (-4960171673/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9091412327/10000000000) := cos_encl2 _ (5813/2048) (isub (-4960171673/5000000000) (-9091412327/10000000000) (imul_py (-9543818301/10000000000) (-2366984343/2500000000) pt98.1 hd8.1 (by norm_num)) (imul_px (-75305009/2000000000) (75305009/2000000000) pt98.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (879329461/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4189378599/10000000000) := sin_encl2 _ (5813/2048) (iadd (879329461/5000000000) (4189378599/10000000000) (imul_nn (2962148667/10000000000) (1492944427/5000000000) pt98.2 hd8.1 (by norm_num)) (imul_nx (-240697949/2000000000) (240697949/2000000000) pt98.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4960171673/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9091412327/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (879329461/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4189378599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1831329043/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-368440361/2500000000) := imul_px (-1831329043/10000000000) (-368440361/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (285087027/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (154674701/2000000000) := imul_nn (285087027/10000000000) (154674701/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (1626232261/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2367258613/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2510371897/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3038149857/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-44386099/500000000) (-25409879/1250000000) hM hS8 (by norm_num)
  have e2 := imul_nn (33615448683/10000000000) (82101252777/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1831329043/1250000000) (-368440361/312500000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (18077094359/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (70107882193/10000000000) := iadd (18077094359/10000000000) (70107882193/10000000000) (iadd (32727726703/10000000000) (16379594749/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (21776266369/10000000000) (2558858607/400000000) hT hS8 (by norm_num)
  have f2 := imul_py (-1139306197/10000000000) (-313796487/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (285087027/1250000000) (154674701/250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (31060693/19531250) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (15707518789/2500000000) := isub (31060693/19531250) (15707518789/2500000000) (isub (2761257857/1250000000) (16277692843/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (9211009/500000000) (85843549/2500000000) hM hr8 (by norm_num)
  have u2 := imul_nn (381749347/1000000000) (10449605289/10000000000) hT hi8 (by norm_num)
  have hY := iadd (80034273/200000000) (2158595897/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3093050371/1250000000) (-4933646709/2500000000) hT hr8 (by norm_num)
  have v2 := imul_py (-145007533/10000000000) (-17817939/5000000000) hM hi8 (by norm_num)
  have hYI := isub (-2470876709/1000000000) (-19589579303/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-21/128) (-13/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-228413257599/1250000000) (-897052001953/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4285/512) (10377/1024) hT h2s (by norm_num)
  have g1 := imul_nx (66102032687/2500000000) (167319932979/5000000000) hw hr8 (by norm_num)
  have g2 := imul_nn (2385933419/10000000000) (7837203967/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (266794064167/10000000000) (13699082797/400000000) g1 g2 (by norm_num)
  have g3 := imul_px (-9279151113/5000000000) (-3083529193/2500000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-28263801859/2000000000) (-2557378883/500000000) hw hi8 (by norm_num)
  have hZI := isub (16294637717/5000000000) (128984892523/10000000000) g3 g4 (by norm_num)
  have hPR2 : (15459709451/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (71674494847/10000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13018668043/5000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (19132012833/2500000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15459709451/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (13018668043/5000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (13/16) (7/8) (3459/256) (3097131/16777216) (15459709451/10000000000) (13018668043/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (3459/256) ≤ t) (h4 : t ≤ (6949/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3459/256) ≤ t ∧ t ≤ (6949/512) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp54 rp55 h1 h2
  have hx2r : (1198798048776814713/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2408339878858617733/256000000000000000) := imul_nn (1198798048776814713/128000000000000000) (2408339878858617733/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3232155/1048576) (3276389/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1589/512) (22117/1048576) (by norm_num) hx2
  have hc2r : (-10000781001/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-623906207/625000000) := cos_encl2 _ (1589/512) (isub (-10000781001/10000000000) (-623906207/625000000) (imul_py (-1249093947/1250000000) (-9990528737/10000000000) pt101.1 hd2.1 (by norm_num)) (imul_px (-321177/400000000) (321177/400000000) pt101.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (169822339/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (73931193/1250000000) := sin_encl2 _ (1589/512) (iadd (169822339/10000000000) (73931193/1250000000) (imul_nn (380593601/10000000000) (190339141/5000000000) pt101.2 hd2.1 (by norm_num)) (imul_nx (-105385631/5000000000) (105385631/5000000000) pt101.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10000781001/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-623906207/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (169822339/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (73931193/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-148662539/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2841988461/5000000000) := imul_px (-148662539/250000000) (-2841988461/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (96695849/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (175839049/5000000000) := imul_nn (96695849/10000000000) (175839049/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (101337461/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2158011539/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (96695849/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (175839049/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3r : (1900049953249884351/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7634256793960874051/512000000000000000) := imul_nn (1900049953249884351/128000000000000000) (7634256793960874051/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2388413/1048576) (2458179/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4733/2048) (34883/1048576) (by norm_num) hx3
  have hc3r : (-6990255517/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6495297561/10000000000) := cos_encl2 _ (4733/2048) (isub (-6990255517/10000000000) (-6495297561/10000000000) (imul_py (-1348928521/2000000000) (-6740910473/10000000000) pt102.1 hd3.1 (by norm_num)) (imul_px (-15350807/625000000) (15350807/625000000) pt102.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1788653851/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1901862287/2500000000) := sin_encl2 _ (4733/2048) (iadd (1788653851/2500000000) (1901862287/2500000000) (imul_nn (7378989573/10000000000) (7383074979/10000000000) pt102.2 hd3.1 (by norm_num)) (imul_nx (-224374169/10000000000) (224374169/10000000000) pt102.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6990255517/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6495297561/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1788653851/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1901862287/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3066565657/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-332543039/1250000000) := imul_px (-3066565657/10000000000) (-332543039/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (732596937/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1668661627/5000000000) := imul_nn (732596937/2500000000) (1668661627/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (986932783/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (827839383/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3027083597/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (461125169/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp60 rp61 h1 h2
  have hx4r : (2397596097555237861/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (481667975771415011/25600000000000000) := imul_nn (2397596097555237861/128000000000000000) (481667975771415011/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6464311/1048576) (6552777/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1589/256) (44233/1048576) (by norm_num) hx4
  have hc4r : (9930051507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5001555251/5000000000) := cos_encl2 _ (1589/256) (isub (9930051507/10000000000) (5001555251/5000000000) (imul_nn (9962145199/10000000000) (997101681/1000000000) pt103.1 hd4.1 (by norm_num)) (imul_nx (-8023423/2500000000) (8023423/2500000000) pt103.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1181420839/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-339511643/10000000000) := sin_encl2 _ (1589/256) (iadd (-1181420839/10000000000) (-339511643/10000000000) (imul_py (-760804701/10000000000) (-760127781/10000000000) pt103.2 hd4.1 (by norm_num)) (imul_px (-210308069/5000000000) (210308069/5000000000) pt103.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9930051507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5001555251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1181420839/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-339511643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3219419513/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (707327013/2000000000) := imul_nn (3219419513/10000000000) (707327013/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-417695513/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-13759123/1250000000) := imul_px (-417695513/10000000000) (-13759123/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (525794037/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5192313831/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (652347021/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (223683023/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp63 rp64 h1 h2
  have hx5r : (5567045739106324653/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1118398405351074551/51200000000000000) := imul_nn (5567045739106324653/256000000000000000) (1118398405351074551/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (759289/262144) (784903/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (377/128) (12807/262144) (by norm_num) hx5
  have hc5r : (-9903265943/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9701005529/10000000000) := cos_encl2 _ (377/128) (isub (-9903265943/10000000000) (-9701005529/10000000000) (imul_py (-9807988149/10000000000) (-9796283323/10000000000) pt104.1 hd5.1 (by norm_num)) (imul_px (-47638897/5000000000) (47638897/5000000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1468727711/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2429390249/10000000000) := sin_encl2 _ (377/128) (iadd (1468727711/10000000000) (2429390249/10000000000) (imul_nn (486973821/2500000000) (487555669/2500000000) pt104.2 hd5.1 (by norm_num)) (imul_nx (-479167573/10000000000) (479167573/10000000000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9903265943/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9701005529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1468727711/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2429390249/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-740442143/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2623634593/10000000000) := imul_px (-740442143/2500000000) (-2623634593/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (397217053/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (363278727/5000000000) := imul_nn (397217053/10000000000) (363278727/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (311145931/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1284339619/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3006605137/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2152742911/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp66 rp67 h1 h2
  have hx6r : (6197696004056611539/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2490187310334387761/102400000000000000) := imul_nn (6197696004056611539/256000000000000000) (2490187310334387761/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (702571/131072) (716821/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (11089/2048) (7125/131072) (by norm_num) hx6
  have hc6r : (6034147733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6873702053/10000000000) := cos_encl2 _ (11089/2048) (isub (6034147733/10000000000) (6873702053/10000000000) (imul_nn (3224576807/5000000000) (1614674043/2500000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-415005881/10000000000) (415005881/10000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7985568391/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7272106483/10000000000) := sin_encl2 _ (11089/2048) (iadd (-7985568391/10000000000) (-7272106483/10000000000) (imul_py (-7634477309/10000000000) (-1524639513/2000000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-175545541/5000000000) (175545541/5000000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (6034147733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6873702053/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7985568391/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7272106483/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (703619431/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (448247117/2500000000) := imul_nn (703619431/5000000000) (448247117/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-1041508049/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-339189271/2000000000) := imul_px (-1041508049/5000000000) (-339189271/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1325911293/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2180833853/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (923589039/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2609539467/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp69 rp70 h1 h2
  have hx7r : (6730903205579096961/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3380532406447890399/128000000000000000) := imul_nn (6730903205579096961/256000000000000000) (3380532406447890399/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (608083/524288) (669869/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (39/32) (30893/524288) (by norm_num) hx7
  have hc7r : (2889108699/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4001292263/10000000000) := cos_encl2 _ (39/32) (isub (2889108699/10000000000) (4001292263/10000000000) (imul_nn (860551861/2500000000) (1724096759/5000000000) pt106.1 hd7.1 (by norm_num)) (imul_px (-110619749/2000000000) (110619749/2000000000) pt106.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4583607471/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (191797421/200000000) := sin_encl2 _ (39/32) (iadd (4583607471/5000000000) (191797421/200000000) (imul_nn (1171299417/1250000000) (293334083/312500000) pt106.2 hd7.1 (by norm_num)) (imul_px (-101590197/5000000000) (101590197/5000000000) pt106.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2889108699/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (4001292263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4583607471/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (191797421/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (297229181/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (185954641/2000000000) := imul_nn (297229181/5000000000) (185954641/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1886231413/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (222838137/1000000000) := imul_nn (1886231413/10000000000) (222838137/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (811570237/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5291440911/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (702455113/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4837920837/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp78 rp79 h1 h2
  have hx8r : (7192788292667318559/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14450039273139371923/512000000000000000) := imul_nn (7192788292667318559/256000000000000000) (14450039273139371923/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3107679/1048576) (3240097/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6199/2048) (66209/1048576) (by norm_num) hx8
  have hc8r : (-10006537371/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9842157393/10000000000) := cos_encl2 _ (6199/2048) (isub (-10006537371/10000000000) (-9842157393/10000000000) (imul_py (-620890567/625000000) (-2478611423/2500000000) pt107.1 hd8.1 (by norm_num)) (imul_px (-72288299/10000000000) (72288299/10000000000) pt107.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (515307249/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (221515331/1250000000) := sin_encl2 _ (6199/2048) (iadd (515307249/10000000000) (221515331/1250000000) (imul_nn (285643461/2500000000) (1144856053/10000000000) pt107.2 hd8.1 (by norm_num)) (imul_nx (-125453319/2000000000) (125453319/2000000000) pt107.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10006537371/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9842157393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (515307249/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (221515331/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2103617023/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-454223179/2500000000) := imul_px (-2103617023/10000000000) (-454223179/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (95127313/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (46567899/1250000000) := imul_nn (95127313/10000000000) (46567899/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (45706557/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (694909639/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (580989553/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5210464029/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-868637049/10000000000) (-42849897/2000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (613294331/156250000) (8839725229/1250000000) hT hI8 (by norm_num)
  have e3 := icmul (-2103617023/1250000000) (-454223179/312500000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (21553263951/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (55968410619/10000000000) := iadd (21553263951/10000000000) (55968410619/10000000000) (iadd (7676440027/2000000000) (70503552347/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (771967679/500000000) (4715749103/1000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-162827001/1250000000) (-108935541/2000000000) hM hI8 (by norm_num)
  have f3 := icmul (95127313/1250000000) (46567899/156250000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (13003685749/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (23849544267/5000000000) := isub (13003685749/10000000000) (23849544267/5000000000) (isub (3196806257/2000000000) (24230053519/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (42583423/1250000000) (4108627/78125000) hM hr8 (by norm_num)
  have u2 := imul_nn (642666749/5000000000) (5056255159/10000000000) hT hi8 (by norm_num)
  have hY := iadd (813000441/5000000000) (1116431883/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2855084901/1000000000) (-24549343377/10000000000) hT hr8 (by norm_num)
  have v2 := imul_py (-46567899/5000000000) (-17836371/10000000000) hM hi8 (by norm_num)
  have hYI := isub (-28533012639/10000000000) (-24456207579/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-13/64) (-9/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-461023797989/2500000000) (-1827071685791/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3459/512) (84826660157/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (41494915469/1250000000) (48490875473/1250000000) hw hr8 (by norm_num)
  have g2 := imul_nn (642666749/10000000000) (126406379/400000000) hwi hi8 (by norm_num)
  have hZ := iadd (332601990501/10000000000) (391087163259/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2230535079/1250000000) (-1534333961/1250000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-68700510917/10000000000) (-4345110503/2500000000) hw hi8 (by norm_num)
  have hZI := isub (-23191931/500000000) (56425839229/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2222678831/1000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (14807308699/2500000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5045391577/2000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (62553364013/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2222678831/1000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5045391577/2000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (3/4) (13/16) (6949/512) (1763489/8388608) (2222678831/1000000000) (5045391577/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

end RB2_G4x_c60
end EM

#print axioms EM.RB2_G4x_c60.tile0
#print axioms EM.RB2_G4x_c60.tile1
#print axioms EM.RB2_G4x_c60.tile2
#print axioms EM.RB2_G4x_c60.tile3
#print axioms EM.RB2_G4x_c60.tile4
#print axioms EM.RB2_G4x_c60.tile5
