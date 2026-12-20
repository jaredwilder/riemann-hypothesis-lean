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
namespace RB2_G4x_c61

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

theorem pt0 : ((-4999961679/5000000000) ≤ Real.cos (3221/1024) ∧ Real.cos (3221/1024) ≤ (-9999923357/10000000000)) ∧ ((-3915149/1000000000) ≤ Real.sin (3221/1024) ∧ Real.sin (3221/1024) ≤ (-39151489/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (13/16) 13 16 (9552849/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 12 16 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-3609849451/5000000000) ≤ Real.cos (4869/2048) ∧ Real.cos (4869/2048) ≤ (-7219698901/10000000000)) ∧ ((6919244739/10000000000) ≤ Real.sin (4869/2048) ∧ Real.sin (4869/2048) ≤ (345962237/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (13/16) 13 16 (6871613/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 12 16 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9999730473/10000000000) ≤ Real.cos (12883/2048) ∧ Real.cos (12883/2048) ≤ (4999865237/5000000000)) ∧ ((36709853/5000000000) ≤ Real.sin (12883/2048) ∧ Real.sin (12883/2048) ≤ (73419707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (13/16) 13 16 (5439337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 12 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2487851509/2500000000) ≤ Real.cos (779/256) ∧ Real.cos (779/256) ≤ (-1990281207/2000000000)) ∧ ((61540063/625000000) ≤ Real.sin (779/256) ∧ Real.sin (779/256) ≤ (984641009/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (13/16) 13 16 (2268697/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 12 16 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((7246733441/10000000000) ≤ Real.cos (11311/2048) ∧ Real.cos (11311/2048) ≤ (3623366721/5000000000)) ∧ ((-3445462757/5000000000) ≤ Real.sin (11311/2048) ∧ Real.sin (11311/2048) ≤ (-6890925513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (13/16) 13 16 (3912657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 12 16 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((2322307859/10000000000) ≤ Real.cos (2737/2048) ∧ Real.cos (2737/2048) ≤ (116115393/500000000)) ∧ ((9726607127/10000000000) ≤ Real.sin (2737/2048) ∧ Real.sin (2737/2048) ≤ (1215825891/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (13/16) 13 16 (3452053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 12 16 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-9999368389/10000000000) ≤ Real.cos (6457/2048) ∧ Real.cos (6457/2048) ≤ (-2499842097/2500000000)) ∧ ((-112391411/10000000000) ≤ Real.sin (6457/2048) ∧ Real.sin (6457/2048) ≤ (-11239141/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (13/16) 13 16 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 12 16 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((84962089/2000000000) ≤ Real.cos (4869/1024) ∧ Real.cos (4869/1024) ≤ (212405223/5000000000)) ∧ ((-999097273/1000000000) ≤ Real.sin (4869/1024) ∧ Real.sin (4869/1024) ≤ (-9990972729/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (13/16) 13 16 (2814475/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 9 (by norm_num) (3/4) 12 16 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-2499635311/2500000000) ≤ Real.cos (6399/2048) ∧ Real.cos (6399/2048) ≤ (-9998541243/10000000000)) ∧ ((85400521/5000000000) ≤ Real.sin (6399/2048) ∧ Real.sin (6399/2048) ≤ (170801043/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 14 16 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((2:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4776427/8388608) :=
  rpow_hi 2 (by norm_num) (13/16) 13 16 (4776427/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-6986021261/10000000000) ≤ Real.cos (4801/2048) ∧ Real.cos (4801/2048) ≤ (-349301063/500000000)) ∧ ((7155103559/10000000000) ≤ Real.sin (4801/2048) ∧ Real.sin (4801/2048) ≤ (178877589/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 14 16 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((3:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3435809/8388608) :=
  rpow_hi 3 (by norm_num) (13/16) 13 16 (3435809/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((49970827/50000000) ≤ Real.cos (6399/1024) ∧ Real.cos (6399/1024) ≤ (9994165401/10000000000)) ∧ ((-170776127/5000000000) ≤ Real.sin (6399/1024) ∧ Real.sin (6399/1024) ≤ (-341552253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 14 16 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((4:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (2719671/8388608) :=
  rpow_hi 4 (by norm_num) (13/16) 13 16 (2719671/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-123643579/125000000) ≤ Real.cos (1533/512) ∧ Real.cos (1533/512) ≤ (-9891486319/10000000000)) ∧ ((91823931/625000000) ≤ Real.sin (1533/512) ∧ Real.sin (1533/512) ≤ (1469182897/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 14 16 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((5:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4537399/16777216) :=
  rpow_hi 5 (by norm_num) (13/16) 13 16 (4537399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1372558451/2000000000) ≤ Real.cos (175/32) ∧ Real.cos (175/32) ≤ (107231129/156250000)) ∧ ((-7273381777/10000000000) ≤ Real.sin (175/32) ∧ Real.sin (175/32) ≤ (-454586361/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 14 16 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((6:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1956331/8388608) :=
  rpow_hi 6 (by norm_num) (13/16) 13 16 (1956331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((1443957413/5000000000) ≤ Real.cos (2617/2048) ∧ Real.cos (2617/2048) ≤ (2887914827/10000000000)) ∧ ((9573920197/10000000000) ≤ Real.sin (2617/2048) ∧ Real.sin (2617/2048) ≤ (4786960099/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 14 16 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((7:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1726029/8388608) :=
  rpow_hi 7 (by norm_num) (13/16) 13 16 (1726029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9986613243/10000000000) ≤ Real.cos (791/256) ∧ Real.cos (791/256) ≤ (-4993306621/5000000000)) ∧ ((258629049/5000000000) ≤ Real.sin (791/256) ∧ Real.sin (791/256) ≤ (517258099/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (7/8) 14 16 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((8:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 8 (by norm_num) (13/16) 13 16 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-239101391/10000000000) ≤ Real.cos (4801/1024) ∧ Real.cos (4801/1024) ≤ (-23910139/1000000000)) ∧ ((-4998570559/5000000000) ≤ Real.sin (4801/1024) ∧ Real.sin (4801/1024) ≤ (-9997141117/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (7/8) 14 16 (2453337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((9:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (175905/1048576) :=
  rpow_hi 9 (by norm_num) (13/16) 13 16 (175905/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-1243621559/1250000000) ≤ Real.cos (6227/2048) ∧ Real.cos (6227/2048) ≤ (-9948972471/10000000000)) ∧ ((40357339/400000000) ≤ Real.sin (6227/2048) ∧ Real.sin (6227/2048) ≤ (252233369/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 8 8 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 7 8 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-2988501029/5000000000) ≤ Real.cos (4529/2048) ∧ Real.cos (4529/2048) ≤ (-5977002057/10000000000)) ∧ ((2004299229/2500000000) ≤ Real.sin (4529/2048) ∧ Real.sin (4529/2048) ≤ (8017196917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 8 8 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((3:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (6415625/16777216) :=
  rpow_hi 3 (by norm_num) (7/8) 7 8 (6415625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((1224551331/1250000000) ≤ Real.cos (6227/1024) ∧ Real.cos (6227/1024) ≤ (9796410649/10000000000)) ∧ ((-80302811/400000000) ≤ Real.sin (6227/1024) ∧ Real.sin (6227/1024) ≤ (-1003785137/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 8 8 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((4:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (4987899/16777216) :=
  rpow_hi 4 (by norm_num) (7/8) 7 8 (4987899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-588745703/625000000) ≤ Real.cos (5733/2048) ∧ Real.cos (5733/2048) ≤ (-9419931247/10000000000)) ∧ ((3356321691/10000000000) ≤ Real.sin (5733/2048) ∧ Real.sin (5733/2048) ≤ (839080423/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 8 8 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((5:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1025797/4194304) :=
  rpow_hi 5 (by norm_num) (7/8) 7 8 (1025797/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((2568810529/5000000000) ≤ Real.cos (2689/512) ∧ Real.cos (2689/512) ≤ (5137621059/10000000000)) ∧ ((-8579326889/10000000000) ≤ Real.sin (2689/512) ∧ Real.sin (2689/512) ≤ (-1072415861/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 8 8 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((6:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3498145/16777216) :=
  rpow_hi 6 (by norm_num) (7/8) 7 8 (3498145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((5045011829/10000000000) ≤ Real.cos (1067/1024) ∧ Real.cos (1067/1024) ≤ (504501183/1000000000)) ∧ ((1079263751/1250000000) ≤ Real.sin (1067/1024) ∧ Real.sin (1067/1024) ≤ (8634110009/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 7 (by norm_num) (1) 8 8 (2396743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((7:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3056747/16777216) :=
  rpow_hi 7 (by norm_num) (7/8) 7 8 (3056747/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 8 (by norm_num) (1) 8 8 (1048575/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((8:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (339959/2097152) :=
  rpow_hi 8 (by norm_num) (7/8) 7 8 (339959/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt68 : ((-9989464429/10000000000) ≤ Real.cos (51/16) ∧ Real.cos (51/16) ≤ (-2497366107/2500000000)) ∧ ((-458912233/10000000000) ≤ Real.sin (51/16) ∧ Real.sin (51/16) ≤ (-57364029/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp69 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (25/32) 25 32 (9762029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 24 32 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((-7662929541/10000000000) ≤ Real.cos (5005/2048) ∧ Real.cos (5005/2048) ≤ (-383146477/500000000)) ∧ ((1284982659/2000000000) ≤ Real.sin (5005/2048) ∧ Real.sin (5005/2048) ≤ (401557081/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (25/32) 25 32 (888953/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 24 32 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((9958342657/10000000000) ≤ Real.cos (187/2048) ∧ Real.cos (187/2048) ≤ (4979171329/5000000000)) ∧ ((911817693/10000000000) ≤ Real.sin (187/2048) ∧ Real.sin (187/2048) ≤ (455908847/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (25/32) 25 32 (5680157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 24 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((-4999994701/5000000000) ≤ Real.cos (6431/2048) ∧ Real.cos (6431/2048) ≤ (-9999989401/10000000000)) ∧ ((14559343/10000000000) ≤ Real.sin (6431/2048) ∧ Real.sin (6431/2048) ≤ (909959/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (25/32) 25 32 (4771439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 24 32 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((993712917/1250000000) ≤ Real.cos (11533/2048) ∧ Real.cos (11533/2048) ≤ (7949703337/10000000000)) ∧ ((-47394399/78125000) ≤ Real.sin (11533/2048) ∧ Real.sin (11533/2048) ≤ (-6066483071/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (25/32) 25 32 (2068993/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 24 32 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((231890237/2000000000) ≤ Real.cos (2979/2048) ∧ Real.cos (2979/2048) ≤ (579725593/5000000000)) ∧ ((4966278107/5000000000) ≤ Real.sin (2979/2048) ∧ Real.sin (2979/2048) ≤ (1986511243/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (25/32) 25 32 (3668485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 24 32 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((-4953003273/5000000000) ≤ Real.cos (6715/2048) ∧ Real.cos (6715/2048) ≤ (-1981201309/2000000000)) ∧ ((-1367857569/10000000000) ≤ Real.sin (6715/2048) ∧ Real.sin (6715/2048) ≤ (-42745549/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (25/32) 25 32 (3305069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 24 32 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((874452797/5000000000) ≤ Real.cos (10011/2048) ∧ Real.cos (10011/2048) ≤ (349781119/2000000000)) ∧ ((-4922939397/5000000000) ≤ Real.sin (10011/2048) ∧ Real.sin (10011/2048) ≤ (-9845878793/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (25/32) 25 32 (753629/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((9:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 9 (by norm_num) (3/4) 24 32 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (13/16) 26 32 (9552849/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((2:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (4881017/8388608) :=
  rpow_hi 2 (by norm_num) (25/32) 25 32 (4881017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (13/16) 26 32 (6871613/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((3:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (7111629/16777216) :=
  rpow_hi 3 (by norm_num) (25/32) 25 32 (7111629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (13/16) 26 32 (5439337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((4:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (2840081/8388608) :=
  rpow_hi 4 (by norm_num) (25/32) 25 32 (2840081/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (13/16) 26 32 (2268697/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((5:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1192861/4194304) :=
  rpow_hi 5 (by norm_num) (25/32) 25 32 (1192861/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (13/16) 26 32 (3912657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((6:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (4137991/16777216) :=
  rpow_hi 6 (by norm_num) (25/32) 25 32 (4137991/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (13/16) 26 32 (3452053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((7:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1834245/8388608) :=
  rpow_hi 7 (by norm_num) (25/32) 25 32 (1834245/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (13/16) 26 32 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((8:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1652537/8388608) :=
  rpow_hi 8 (by norm_num) (25/32) 25 32 (1652537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (6949/512) ≤ t) (h4 : t ≤ (1745/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6949/512) ≤ t ∧ t ≤ (1745/128) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2408339878852294143/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (120954183007865533/12800000000000000) := imul_nn (2408339878852294143/256000000000000000) (120954183007865533/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1638081/524288) (1660223/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3221/1024) (11071/524288) (by norm_num) hx2
  have hc2r : (-10000750091/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9996867159/10000000000) := cos_encl2 _ (3221/1024) (isub (-10000750091/10000000000) (-9996867159/10000000000) (imul_py (-4999961679/5000000000) (-2499423473/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-826733/10000000000) (826733/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-250312439/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (172018189/10000000000) := sin_encl2 _ (3221/1024) (iadd (-250312439/10000000000) (172018189/10000000000) (imul_py (-3915149/1000000000) (-978569/250000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-211160949/10000000000) (211160949/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10000750091/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9996867159/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-250312439/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (172018189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5946483181/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-569215789/1000000000) := imul_px (-5946483181/10000000000) (-569215789/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-148836707/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (20456531/2000000000) := imul_px (-148836707/10000000000) (20456531/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (4053516819/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (430784211/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-148836707/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (20456531/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3817128396974109961/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (383415688745480651/25600000000000000) := imul_nn (3817128396974109961/256000000000000000) (383415688745480651/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2457941/1048576) (2527915/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4869/2048) (34987/1048576) (by norm_num) hx3
  have hc3r : (-7450567829/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1396962223/2000000000) := cos_encl2 _ (4869/2048) (isub (-7450567829/10000000000) (-1396962223/2000000000) (imul_py (-3609849451/5000000000) (-3607840021/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-230868927/10000000000) (230868927/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6674499187/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3580069341/5000000000) := sin_encl2 _ (4869/2048) (iadd (6674499187/10000000000) (3580069341/5000000000) (imul_nn (6915393129/10000000000) (345962237/500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-120446971/5000000000) (120446971/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7450567829/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1396962223/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6674499187/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3580069341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1634250377/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1430419649/5000000000) := imul_px (-1634250377/5000000000) (-1430419649/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2733741723/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3141091957/10000000000) := imul_nn (2733741723/10000000000) (3141091957/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (157003213/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (361750703/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (323113127/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (810843653/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4816679757707819571/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24190836601557611/1280000000000000) := imul_nn (4816679757707819571/256000000000000000) (24190836601557611/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3275925/524288) (3320171/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (12883/2048) (22123/524288) (by norm_num) hx4
  have hc4r : (4993865023/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10002828513/10000000000) := cos_encl2 _ (12883/2048) (isub (4993865023/5000000000) (10002828513/10000000000) (imul_nn (1998165617/2000000000) (4999865237/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3098039/10000000000) (3098039/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-348597023/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (495371073/10000000000) := sin_encl2 _ (12883/2048) (iadd (-348597023/10000000000) (495371073/10000000000) (imul_nn (73354343/10000000000) (73419707/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-210975683/5000000000) (210975683/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4993865023/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10002828513/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-348597023/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (495371073/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1619059729/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3536535367/10000000000) := imul_nn (1619059729/5000000000) (3536535367/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-12324771/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (87570097/5000000000) := imul_px (-12324771/1000000000) (87570097/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (4023135523/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4983538179/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1230828653/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1709257403/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11183984053498077483/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56169383143981151/2560000000000000) := imul_nn (11183984053498077483/512000000000000000) (56169383143981151/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3139605/1048576) (3241963/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (779/256) (51179/1048576) (by norm_num) hx5
  have hc5r : (-9999464491/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2472873577/2500000000) := cos_encl2 _ (779/256) (isub (-9999464491/10000000000) (-2472873577/2500000000) (imul_py (-2487851509/2500000000) (-9939552763/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-9611691/2000000000) (9611691/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (497758987/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1470350209/10000000000) := sin_encl2 _ (779/256) (iadd (497758987/10000000000) (1470350209/10000000000) (imul_nn (983468187/10000000000) (984641009/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-1214273/25000000) (1214273/25000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9999464491/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2472873577/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (497758987/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1470350209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-149526933/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2675152237/10000000000) := imul_px (-149526933/500000000) (-2675152237/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (134618797/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (439737463/10000000000) := imul_nn (134618797/10000000000) (439737463/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1032596863/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1154192971/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2596276103/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3858252269/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12450936551659263829/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (125064810952180361/5120000000000000) := imul_nn (12450936551659263829/512000000000000000) (125064810952180361/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5734323/1048576) (5848141/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11311/2048) (56909/1048576) (by norm_num) hx6
  have hc6r : (3431035969/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7620722243/10000000000) := cos_encl2 _ (11311/2048) (isub (3431035969/5000000000) (7620722243/10000000000) (imul_nn (7236060739/10000000000) (3623366721/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-373988801/10000000000) (373988801/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3642112477/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6487477391/10000000000) := sin_encl2 _ (11311/2048) (iadd (-3642112477/5000000000) (-6487477391/10000000000) (imul_py (-3445462757/5000000000) (-6880776831/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-4916243/125000000) (4916243/125000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3431035969/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7620722243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3642112477/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6487477391/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1600321161/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (496961717/2500000000) := imul_nn (1600321161/10000000000) (496961717/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-118754523/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1512961019/10000000000) := imul_px (-118754523/625000000) (-1512961019/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (329114753/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (429623281/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (139240747/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1876233/8000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13522129625778879671/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (169780660505153799/6400000000000000) := imul_nn (13522129625778879671/512000000000000000) (169780660505153799/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (83713/65536) (91455/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (2737/2048) (3871/65536) (by norm_num) hx7
  have hc7r : (1743737437/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2896827151/10000000000) := cos_encl2 _ (2737/2048) (isub (1743737437/10000000000) (2896827151/10000000000) (imul_nn (289782091/1250000000) (116115393/500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-574519291/10000000000) (574519291/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2393117099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931889179/5000000000) := sin_encl2 _ (2737/2048) (iadd (2393117099/2500000000) (4931889179/5000000000) (imul_nn (4854819813/5000000000) (1215825891/1250000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-13717123/1000000000) (13717123/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1743737437/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2896827151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2393117099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4931889179/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (89697153/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (673130601/10000000000) := imul_nn (89697153/2500000000) (673130601/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (61550491/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2292028727/10000000000) := imul_nn (61550491/312500000) (2292028727/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (747926659/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4969363411/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2665819447/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4637319977/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14450039273126683049/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (725725098046573723/25600000000000000) := imul_nn (14450039273126683049/512000000000000000) (725725098046573723/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3239851/1048576) (3372117/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6457/2048) (66133/1048576) (by norm_num) hx8
  have hc8r : (-5003228421/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-62327453/62500000) := cos_encl2 _ (6457/2048) (isub (-5003228421/5000000000) (-62327453/62500000) (imul_py (-9999368389/10000000000) (-9979480933/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-7088453/10000000000) (7088453/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-185761253/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (129621431/2500000000) := sin_encl2 _ (6457/2048) (iadd (-185761253/2500000000) (129621431/2500000000) (imul_py (-112391411/10000000000) (-112167877/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-630653601/10000000000) (630653601/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-5003228421/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-62327453/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-185761253/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (129621431/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1051800047/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-460233629/2500000000) := imul_px (-1051800047/5000000000) (-460233629/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-9762881/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (27249571/2500000000) := imul_px (-9762881/625000000) (27249571/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (444053271/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (625685779/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2509613351/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4746318261/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3817128396975722129/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (766831377490651739/25600000000000000) := imul_nn (3817128396975722129/128000000000000000) (766831377490651739/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2457941/524288) (2527915/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4869/1024) (34987/524288) (by norm_num) hx9
  have hc9r : (-30357137/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1091532101/10000000000) := cos_encl2 _ (4869/1024) (isub (-30357137/1250000000) (1091532101/10000000000) (imul_nn (423864559/10000000000) (212405223/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-133344331/2000000000) (133344331/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-5009660677/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4970189067/5000000000) := sin_encl2 _ (4869/1024) (iadd (-5009660677/5000000000) (-4970189067/5000000000) (imul_py (-999097273/1000000000) (-4984363379/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-1771789/625000000) (1771789/625000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-30357137/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1091532101/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-5009660677/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4970189067/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-46737903/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (210065599/10000000000) := imul_px (-46737903/10000000000) (210065599/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1928220653/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1667555913/10000000000) := imul_px (-1928220653/10000000000) (-1667555913/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (841368639/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1669247247/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (290696349/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (769690587/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-104327953/1250000000) (-157756619/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (7890816129/10000000000) (41972189823/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-420641127/10000000000) (1890590391/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (3317775689/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (8741004719/2000000000) := iadd (3317775689/5000000000) (8741004719/2000000000) (iadd (1411238501/2000000000) (10453608301/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11419278657/10000000000) (45513069469/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-769690587/10000000000) (-10901113/1000000000) hM hI9 (by norm_num)
  have f3 := icmul (-17353985877/10000000000) (-15008003217/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (6634073251/2500000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (63636745933/10000000000) := isub (6634073251/2500000000) (63636745933/10000000000) (isub (11528289787/10000000000) (5785345007/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-131291/25000000) (2921119/2500000000) hM hr9 (by norm_num)
  have u2 := imul_px (-26287070621/10000000000) (-4526502359/2000000000) hT hi9 (by norm_num)
  have hY := iadd (-26339587021/10000000000) (-22620827319/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-637169069/10000000000) (715946231/2500000000) hT hr9 (by norm_num)
  have v2 := imul_nx (312666733/10000000000) (120513791/2500000000) hM hi9 (by norm_num)
  have hYI := isub (-1119224233/10000000000) (2551118191/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-13/64) (-9/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-930283508301/5000000000) (-368694038391/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6949/1024) (8725/1024) hT h2s (by norm_num)
  have g1 := imul_nx (-39084112483/10000000000) (347836003/400000000) hw hr9 (by norm_num)
  have g2 := imul_px (-16429419139/10000000000) (-11316255897/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-27756765811/5000000000) (-1310177911/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-99557667/2500000000) (894932789/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (307408961903/10000000000) (358758374771/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-359156605439/10000000000) (-12224763853/400000000) g3 g4 (by norm_num)
  have hPR2 : (3486390171/2000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (56850554553/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (21935209783/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (61366551603/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3486390171/2000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (21935209783/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (3/4) (13/16) (1745/128) (3228779/16777216) (3486390171/2000000000) (21935209783/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (3459/256) ≤ t) (h4 : t ≤ (1745/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3459/256) ≤ t ∧ t ≤ (1745/128) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (1198798048776814713/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (120954183007865533/12800000000000000) := imul_nn (1198798048776814713/128000000000000000) (120954183007865533/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3232155/1048576) (3320421/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6399/2048) (44133/1048576) (by norm_num) hx2
  have hc2r : (-5002865003/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-124781207/125000000) := cos_encl2 _ (6399/2048) (isub (-5002865003/5000000000) (-124781207/125000000) (imul_py (-2499635311/2500000000) (-4994842661/5000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-3594381/5000000000) (3594381/5000000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-250173931/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (591624733/10000000000) := sin_encl2 _ (6399/2048) (iadd (-250173931/10000000000) (591624733/10000000000) (imul_nn (170649759/10000000000) (170801043/10000000000) pt24.2 hd2.1 (by norm_num)) (imul_nx (-42082369/1000000000) (42082369/1000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-5002865003/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-124781207/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-250173931/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (591624733/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5697207327/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-8708789/16000000) := imul_px (-5697207327/10000000000) (-8708789/16000000) hp2 hc2 (by norm_num)
  have hi2 : (-142447653/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (336867851/10000000000) := imul_px (-142447653/10000000000) (336867851/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4302792673/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7291211/16000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-142447653/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (336867851/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (1900049953249884351/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (383415688745480651/25600000000000000) := imul_nn (1900049953249884351/128000000000000000) (383415688745480651/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2388309/1048576) (2527915/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4801/2048) (69803/1048576) (by norm_num) hx3
  have hc3r : (-7462331699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6494231631/10000000000) := cos_encl2 _ (4801/2048) (isub (-7462331699/10000000000) (-6494231631/10000000000) (imul_py (-6986021261/10000000000) (-6970542069/10000000000) pt27.1 hd3.1 (by norm_num)) (imul_px (-238155219/5000000000) (238155219/5000000000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6674194983/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7620158303/10000000000) := sin_encl2 _ (4801/2048) (iadd (6674194983/10000000000) (7620158303/10000000000) (imul_nn (3569624863/5000000000) (178877589/250000000) pt27.2 hd3.1 (by norm_num)) (imul_nx (-465054743/10000000000) (465054743/10000000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7462331699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6494231631/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6674194983/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7620158303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3056424429/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2483399053/10000000000) := imul_px (-3056424429/10000000000) (-2483399053/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1276108587/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (624213421/2000000000) := imul_nn (1276108587/5000000000) (624213421/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (311592061/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1036803911/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2409769521/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (864483739/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (2397596097555237861/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24190836601557611/1280000000000000) := imul_nn (2397596097555237861/128000000000000000) (24190836601557611/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6464311/1048576) (6640841/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (6399/1024) (88265/1048576) (by norm_num) hx4
  have hc4r : (9930007497/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5011457963/5000000000) := cos_encl2 _ (6399/1024) (isub (9930007497/10000000000) (5011457963/5000000000) (imul_nn (4979379011/5000000000) (9994165401/10000000000) pt30.1 hd4.1 (by norm_num)) (imul_nx (-1150021/400000000) (1150021/400000000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-295705439/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (250463651/5000000000) := sin_encl2 _ (6399/1024) (iadd (-295705439/2500000000) (250463651/5000000000) (imul_py (-170776127/5000000000) (-1701711/50000000) pt30.2 hd4.1 (by norm_num)) (imul_px (-420634751/5000000000) (420634751/5000000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9930007497/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5011457963/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-295705439/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (250463651/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2952207613/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3249530051/10000000000) := imul_nn (2952207613/10000000000) (3249530051/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-191741349/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (32481133/2000000000) := imul_px (-191741349/5000000000) (32481133/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (4198575857/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5323137873/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2026286823/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3620340621/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (5567045739106324653/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56169383143981151/2560000000000000) := imul_nn (5567045739106324653/256000000000000000) (56169383143981151/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (47459/16384) (50653/16384) hx5r (by norm_num)
  have hd5 := dtrig _ (1533/512) (1597/16384) (by norm_num) hx5
  have hc5r : (-10034692197/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9701290867/10000000000) := cos_encl2 _ (1533/512) (isub (-10034692197/10000000000) (-9701290867/10000000000) (imul_py (-123643579/125000000) (-1230562093/1250000000) pt33.1 hd5.1 (by norm_num)) (imul_px (-143205877/10000000000) (143205877/10000000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (62256157/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2433337173/10000000000) := sin_encl2 _ (1533/512) (iadd (62256157/1250000000) (2433337173/10000000000) (imul_nn (365550883/2500000000) (1469182897/10000000000) pt33.2 hd5.1 (by norm_num)) (imul_nx (-241038569/2500000000) (241038569/2500000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-10034692197/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9701290867/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (62256157/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2433337173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2713883063/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2372632727/10000000000) := imul_px (-2713883063/10000000000) (-2372632727/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (121807291/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (329048087/5000000000) := imul_nn (121807291/10000000000) (329048087/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (742346397/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1475252573/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1074047057/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (855687359/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (6197696004056611539/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (125064810952180361/5120000000000000) := imul_nn (6197696004056611539/256000000000000000) (125064810952180361/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (702571/131072) (731029/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (175/32) (14229/131072) (by norm_num) hx6
  have hc6r : (6032764773/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3826190399/5000000000) := cos_encl2 _ (175/32) (isub (6032764773/10000000000) (3826190399/5000000000) (imul_nn (1364470663/2000000000) (107231129/156250000) pt36.1 hd6.1 (by norm_num)) (imul_nx (-394794271/5000000000) (394794271/5000000000) pt36.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8018397273/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1297101589/2000000000) := sin_encl2 _ (175/32) (iadd (-8018397273/10000000000) (-1297101589/2000000000) (imul_py (-7273381777/10000000000) (-7230523441/10000000000) pt36.2 hd6.1 (by norm_num)) (imul_px (-93126937/1250000000) (93126937/1250000000) pt36.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (6032764773/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3826190399/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8018397273/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1297101589/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (78616499/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (446158343/2500000000) := imul_nn (78616499/625000000) (446158343/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-186999311/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-84516461/625000000) := imul_px (-186999311/1000000000) (-84516461/625000000) hp6 hs6 (by norm_num)
  have hS6 : (1371278389/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2367569259/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (69525251/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2926173419/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7r : (6730903205579096961/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (169780660505153799/6400000000000000) := imul_nn (6730903205579096961/256000000000000000) (169780660505153799/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1216187/1048576) (1463621/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2617/2048) (123717/1048576) (by norm_num) hx7
  have hc7r : (1738228107/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4017500747/10000000000) := cos_encl2 _ (2617/2048) (isub (1738228107/10000000000) (4017500747/10000000000) (imul_nn (2867814027/10000000000) (2887914827/10000000000) pt39.1 hd7.1 (by norm_num)) (imul_px (-882489/7812500) (882489/7812500) pt39.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9166549963/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2478663231/2500000000) := sin_encl2 _ (2617/2048) (iadd (9166549963/10000000000) (2478663231/2500000000) (imul_nn (9507282689/10000000000) (4786960099/5000000000) pt39.2 hd7.1 (by norm_num)) (imul_px (-170366363/5000000000) (170366363/5000000000) pt39.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1738228107/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (4017500747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9166549963/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2478663231/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (79174561/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (165327139/2000000000) := imul_nn (79174561/2500000000) (165327139/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (167010893/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1020013003/5000000000) := imul_nn (167010893/1000000000) (1020013003/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1529627511/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5561774213/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (974104967/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (198647977/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 8 (by norm_num) rp43 rp44 h1 h2
  have hx8r : (7192788292667318559/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (725725098046573723/25600000000000000) := imul_nn (7192788292667318559/256000000000000000) (725725098046573723/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3107755/1048576) (3372117/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (791/256) (132181/1048576) (by norm_num) hx8
  have hc8r : (-10051817571/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9842062651/10000000000) := cos_encl2 _ (791/256) (isub (-10051817571/10000000000) (-9842062651/10000000000) (imul_py (-9986613243/10000000000) (-9907266979/10000000000) pt42.1 hd8.1 (by norm_num)) (imul_px (-8150541/1250000000) (8150541/1250000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1864351/25000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (355229369/2000000000) := sin_encl2 _ (791/256) (iadd (-1864351/25000000) (355229369/2000000000) (imul_nn (256574173/5000000000) (517258099/10000000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-629444373/5000000000) (629444373/5000000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10051817571/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9842062651/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1864351/25000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (355229369/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1855599631/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-797722727/5000000000) := imul_px (-1855599631/10000000000) (-797722727/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-137666209/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (65576547/2000000000) := imul_px (-137666209/10000000000) (65576547/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (1203655391/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3966328759/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (72421749/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (66176027/125000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (175905/1048576) := rpow_mid 9 (by norm_num) rp46 rp47 h1 h2
  have hx9r : (1900049953250686839/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (766831377490651739/25600000000000000) := imul_nn (1900049953250686839/64000000000000000) (766831377490651739/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2388309/524288) (2527915/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4801/1024) (69803/524288) (by norm_num) hx9
  have hc9r : (-157010733/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1094023693/10000000000) := cos_encl2 _ (4801/1024) (isub (-157010733/1000000000) (1094023693/10000000000) (imul_py (-239101391/10000000000) (-118491123/5000000000) pt45.1 hd9.1 (by norm_num)) (imul_nx (-1331005939/10000000000) (1331005939/10000000000) pt45.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2507243689/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9876703307/10000000000) := sin_encl2 _ (4801/1024) (iadd (-2507243689/2500000000) (-9876703307/10000000000) (imul_py (-4998570559/5000000000) (-1981707389/2000000000) pt45.2 hd9.1 (by norm_num)) (imul_nx (-15916819/5000000000) (15916819/5000000000) pt45.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-157010733/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1094023693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2507243689/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9876703307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-65848763/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (183529127/10000000000) := imul_px (-65848763/2500000000) (183529127/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-841210749/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-722136547/5000000000) := imul_px (-841210749/5000000000) (-722136547/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (940260339/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2074928943/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (128122227/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1924904533/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-389049177/5000000000) (-58766271/5000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (216393937/1250000000) (26241862579/5000000000) hT hI9 (by norm_num)
  have e3 := icmul (-592638867/2500000000) (1651762143/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-708751163/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (54017954759/10000000000) := iadd (-708751163/5000000000) (54017954759/10000000000) (iadd (476526571/5000000000) (6545774077/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3176133313/2500000000) (28287117231/5000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-902299/12500000) (-8007639/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (-7570896741/5000000000) (-6499228923/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (3214875797/1250000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (9054733393/1250000000) := isub (3214875797/1250000000) (9054733393/1250000000) (isub (1272054853/1000000000) (28648036831/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-537683/156250000) (49386573/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-22936136829/10000000000) (-4878652961/2500000000) hT hi9 (by norm_num)
  have hY := iadd (-22970548541/10000000000) (-19465225271/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1795407679/5000000000) (2502018177/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (22566767/1250000000) (315454031/10000000000) hM hi9 (by norm_num)
  have hYI := isub (-3906269389/10000000000) (2321484041/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-21/128) (-13/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-930088195801/5000000000) (-1826681060791/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (84448242187/10000000000) (5235/512) hT h2s (by norm_num)
  have g1 := imul_nx (-17069827461/5000000000) (2449806287/500000000) hw hr9 (by norm_num)
  have g2 := imul_px (-8601051311/5000000000) (-6098316201/5000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-6417719693/1250000000) (18399746669/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2693111519/10000000000) (1876513633/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (263822630741/10000000000) (312960075131/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-6313063733/200000000) (-65486529277/2500000000) g3 g4 (by norm_num)
  have hPR2 : (1567944733/2000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (1646099127/250000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (21635549663/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (71965574829/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1567944733/2000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (21635549663/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (13/16) (7/8) (1745/128) (175905/1048576) (1567944733/2000000000) (21635549663/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (857/64) ≤ t) (h4 : t ≤ (3459/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (857/64) ≤ t ∧ t ≤ (3459/256) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2r : (297013566869537499/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1198798048779962403/128000000000000000) := imul_nn (297013566869537499/32000000000000000) (1198798048779962403/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1572071/524288) (1616153/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6227/2048) (22041/524288) (by norm_num) hx2
  have hc2r : (-4995693953/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4948882687/5000000000) := cos_encl2 _ (6227/2048) (isub (-4995693953/5000000000) (-4948882687/5000000000) (imul_py (-1243621559/1250000000) (-1242522601/1250000000) pt48.1 hd2.1 (by norm_num)) (imul_px (-21207717/5000000000) (21207717/5000000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (589788383/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (713593499/5000000000) := sin_encl2 _ (6227/2048) (iadd (589788383/10000000000) (713593499/5000000000) (imul_nn (201608381/2000000000) (252233369/2500000000) pt48.2 hd2.1 (by norm_num)) (imul_nx (-209126761/5000000000) (209126761/5000000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4995693953/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4948882687/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (589788383/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (713593499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5447844143/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4948881507/10000000000) := imul_px (-5447844143/10000000000) (-4948881507/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (294894121/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (778179409/10000000000) := imul_nn (294894121/10000000000) (778179409/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4552155857/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5051118493/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (294894121/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (778179409/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp52 rp53 h1 h2
  have hx3r : (470755365693885773/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3800099906506067541/256000000000000000) := imul_nn (470755365693885773/32000000000000000) (3800099906506067541/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2248915/1048576) (2388781/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4529/2048) (69933/1048576) (by norm_num) hx3
  have hc3r : (-3255847713/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1085803169/2000000000) := cos_encl2 _ (4529/2048) (isub (-3255847713/5000000000) (-1085803169/2000000000) (imul_py (-2988501029/5000000000) (-5963709213/10000000000) pt51.1 hd3.1 (by norm_num)) (imul_px (-66836671/1250000000) (66836671/1250000000) pt51.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7600740653/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1683164589/2000000000) := sin_encl2 _ (4529/2048) (iadd (7600740653/10000000000) (1683164589/2000000000) (imul_nn (7999366681/10000000000) (8017196917/10000000000) pt51.2 hd3.1 (by norm_num)) (imul_nx (-99656507/2500000000) (99656507/2500000000) pt51.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-3255847713/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1085803169/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7600740653/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1683164589/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2490079163/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1809671193/10000000000) := imul_px (-2490079163/10000000000) (-1809671193/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (63339479/250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (804554881/2500000000) := imul_nn (63339479/250000000) (804554881/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (1031038347/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (32414473/100000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2828473281/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3996398933/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4r : (594027133739473503/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (239759609755838901/12800000000000000) := imul_nn (594027133739473503/32000000000000000) (239759609755838901/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6288285/1048576) (6464611/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (6227/1024) (88163/1048576) (by norm_num) hx4
  have hc4r : (9592989967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9965204727/10000000000) := cos_encl2 _ (6227/1024) (isub (9592989967/10000000000) (9965204727/10000000000) (imul_nn (1952356809/2000000000) (9796410649/10000000000) pt54.1 hd4.1 (by norm_num)) (imul_nx (-84397039/5000000000) (84397039/5000000000) pt54.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2831240617/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1176803931/10000000000) := sin_encl2 _ (6227/1024) (iadd (-2831240617/10000000000) (-1176803931/10000000000) (imul_py (-80302811/400000000) (-2000474273/10000000000) pt54.2 hd4.1 (by norm_num)) (imul_px (-411835171/5000000000) (411835171/5000000000) pt54.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9592989967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9965204727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2831240617/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1176803931/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (599561587/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2962674779/10000000000) := imul_nn (599561587/2500000000) (2962674779/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-841733351/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-147100421/5000000000) := imul_px (-841733351/10000000000) (-147100421/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2230161521/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6204122079/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (198673993/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3702198091/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp58 rp59 h1 h2
  have hx5r : (1379288290955224119/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (556704573911263041/25600000000000000) := imul_nn (1379288290955224119/64000000000000000) (556704573911263041/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2833065/1048576) (3037527/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5733/2048) (102231/1048576) (by norm_num) hx5
  have hc5r : (-9747156097/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4523968403/5000000000) := cos_encl2 _ (5733/2048) (isub (-9747156097/10000000000) (-4523968403/5000000000) (imul_py (-588745703/625000000) (-1875032331/2000000000) pt57.1 hd5.1 (by norm_num)) (imul_px (-327224849/10000000000) (327224849/10000000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1210986671/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2137359317/5000000000) := sin_encl2 _ (5733/2048) (iadd (1210986671/5000000000) (2137359317/5000000000) (imul_nn (835092571/2500000000) (839080423/2500000000) pt57.2 hd5.1 (by norm_num)) (imul_nx (-459198471/5000000000) (459198471/5000000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9747156097/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4523968403/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1210986671/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2137359317/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-595963209/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-904793087/5000000000) := imul_px (-595963209/2500000000) (-904793087/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (9687887/200000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (261365983/2500000000) := imul_nn (9687887/200000000) (261365983/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (1038235103/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (878907181/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (61778357/250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4747662023/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp61 rp62 h1 h2
  have hx6r : (1535537865127642697/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1239539200812584151/51200000000000000) := imul_nn (1535537865127642697/64000000000000000) (1239539200812584151/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2696529/524288) (2810543/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (2689/512) (57007/524288) (by norm_num) hx6
  have hc6r : (4174401501/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1517617587/2500000000) := cos_encl2 _ (2689/512) (isub (4174401501/10000000000) (1517617587/2500000000) (imul_nn (510725079/1000000000) (5137621059/10000000000) pt60.1 hd6.1 (by norm_num)) (imul_nx (-932849289/10000000000) (932849289/10000000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9137951851/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7969986537/10000000000) := sin_encl2 _ (2689/512) (iadd (-9137951851/10000000000) (-7969986537/10000000000) (imul_py (-8579326889/10000000000) (-8528611499/10000000000) pt60.2 hd6.1 (by norm_num)) (imul_px (-279312481/5000000000) (279312481/5000000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4174401501/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1517617587/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9137951851/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7969986537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (695732919/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (126572761/1000000000) := imul_nn (695732919/10000000000) (126572761/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1905314957/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-664164911/5000000000) := imul_px (-1905314957/10000000000) (-664164911/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (177421/640000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1132052703/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (565819323/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3419332201/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3056747/16777216) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7r : (1667644997739602803/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1682725801396352409/64000000000000000) := imul_nn (1667644997739602803/64000000000000000) (1682725801396352409/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (242255/262144) (304049/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1067/1024) (30897/262144) (by norm_num) hx7
  have hc7r : (1996165307/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (37891571/62500000) := cos_encl2 _ (1067/1024) (isub (1996165307/5000000000) (37891571/62500000) (imul_nn (156561567/312500000) (504501183/1000000000) pt63.1 hd7.1 (by norm_num)) (imul_px (-101763953/1000000000) (101763953/1000000000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1994880103/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2307182183/2500000000) := sin_encl2 _ (1067/1024) (iadd (1994880103/2500000000) (2307182183/2500000000) (imul_nn (1714827827/2000000000) (8634110009/10000000000) pt63.2 hd7.1 (by norm_num)) (imul_px (-594618723/10000000000) (594618723/10000000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1996165307/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (37891571/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1994880103/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2307182183/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (285166217/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (552296381/5000000000) := imul_nn (285166217/5000000000) (552296381/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (284982617/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (336288081/2000000000) := imul_nn (284982617/2500000000) (336288081/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (3342535559/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6764856277/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1705749791/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2550386303/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-169121407/2000000000) (0) hM hS7 (by norm_num)
  have e2 := imul_nn (4568211159/2000000000) (3446010243/500000000) hT hI7 (by norm_num)
  have e3 := icmul (1996163519/5000000000) (3866074667/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (12993887899/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (38326177097/5000000000) := iadd (12993887899/5000000000) (38326177097/5000000000) (iadd (549886219/250000000) (3446010243/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (44758640219/10000000000) (91404835399/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-19924893/312500000) (0) hM hI7 (by norm_num)
  have f3 := icmul (1994878319/2500000000) (2354016567/2000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4123569673/1250000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (84062918699/10000000000) := isub (4123569673/1250000000) (84062918699/10000000000) (isub (44758640219/10000000000) (3681697279/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-8629631/625000000) (0) hM hr7 (by norm_num)
  have u2 := imul_nn (15264381423/10000000000) (2839893731/1250000000) hT hi7 (by norm_num)
  have hY := iadd (15126307327/10000000000) (2839893731/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (7637107749/10000000000) (7462473367/5000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-210180051/10000000000) (0) hM hi7 (by norm_num)
  have hYI := isub (7637107749/10000000000) (3027025357/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-114182214737/625000000) (-896544189453/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2571/256) (3459/256) hT h2s (by norm_num)
  have g1 := imul_py (-201799756717/10000000000) (-102265645951/10000000000) hw hr7 (by norm_num)
  have g2 := imul_nn (11448286067/10000000000) (2839893731/1250000000) hwi hi7 (by norm_num)
  have hZ := iadd (-3807029413/200000000) (-79546496103/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (5727830811/10000000000) (7462473367/5000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-153592471513/5000000000) (-204399607493/10000000000) hw hi7 (by norm_num)
  have hZI := isub (6566482447/312500000) (2013186811/62500000) g3 g4 (by norm_num)
  have hPR2 : (12362111937/10000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (13628443687/2000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (27922511113/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (8407900637/1000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12362111937/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (27922511113/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (7/8) (1) (3459/256) (3056747/16777216) (12362111937/10000000000) (27922511113/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (3459/256) ≤ t) (h4 : t ≤ (1745/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3459/256) ≤ t ∧ t ≤ (1745/128) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2r : (1198798048776814713/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (120954183007865533/12800000000000000) := imul_nn (1198798048776814713/128000000000000000) (120954183007865533/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3232155/1048576) (3320421/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6399/2048) (44133/1048576) (by norm_num) hx2
  have hc2r : (-5002865003/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-124781207/125000000) := cos_encl2 _ (6399/2048) (isub (-5002865003/5000000000) (-124781207/125000000) (imul_py (-2499635311/2500000000) (-4994842661/5000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-3594381/5000000000) (3594381/5000000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-250173931/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (591624733/10000000000) := sin_encl2 _ (6399/2048) (iadd (-250173931/10000000000) (591624733/10000000000) (imul_nn (170649759/10000000000) (170801043/10000000000) pt24.2 hd2.1 (by norm_num)) (imul_nx (-42082369/1000000000) (42082369/1000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-5002865003/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-124781207/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-250173931/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (591624733/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-545566423/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4991247089/10000000000) := imul_px (-545566423/1000000000) (-4991247089/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-27281667/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (80646437/2500000000) := imul_px (-27281667/2000000000) (80646437/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (454433577/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5008752911/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-27281667/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (80646437/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp52 rp53 h1 h2
  have hx3r : (1900049953249884351/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (383415688745480651/25600000000000000) := imul_nn (1900049953249884351/128000000000000000) (383415688745480651/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2388309/1048576) (2527915/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4801/2048) (69803/1048576) (by norm_num) hx3
  have hc3r : (-7462331699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6494231631/10000000000) := cos_encl2 _ (4801/2048) (isub (-7462331699/10000000000) (-6494231631/10000000000) (imul_py (-6986021261/10000000000) (-6970542069/10000000000) pt27.1 hd3.1 (by norm_num)) (imul_px (-238155219/5000000000) (238155219/5000000000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6674194983/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7620158303/10000000000) := sin_encl2 _ (4801/2048) (iadd (6674194983/10000000000) (7620158303/10000000000) (imul_nn (3569624863/5000000000) (178877589/250000000) pt27.2 hd3.1 (by norm_num)) (imul_nx (-465054743/10000000000) (465054743/10000000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7462331699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6494231631/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6674194983/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7620158303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2853603471/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2164742973/10000000000) := imul_px (-2853603471/10000000000) (-2164742973/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (556182683/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (291395653/1000000000) := imul_nn (556182683/2500000000) (291395653/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (1690732299/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1422004969/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2088322397/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1618271139/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4r : (2397596097555237861/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24190836601557611/1280000000000000) := imul_nn (2397596097555237861/128000000000000000) (24190836601557611/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6464311/1048576) (6640841/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (6399/1024) (88265/1048576) (by norm_num) hx4
  have hc4r : (9930007497/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5011457963/5000000000) := cos_encl2 _ (6399/1024) (isub (9930007497/10000000000) (5011457963/5000000000) (imul_nn (4979379011/5000000000) (9994165401/10000000000) pt30.1 hd4.1 (by norm_num)) (imul_nx (-1150021/400000000) (1150021/400000000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-295705439/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (250463651/5000000000) := sin_encl2 _ (6399/1024) (iadd (-295705439/2500000000) (250463651/5000000000) (imul_py (-170776127/5000000000) (-1701711/50000000) pt30.2 hd4.1 (by norm_num)) (imul_px (-420634751/5000000000) (420634751/5000000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9930007497/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5011457963/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-295705439/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (250463651/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (248250069/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2979832431/10000000000) := imul_nn (248250069/1000000000) (2979832431/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-351655213/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (148926663/10000000000) := imul_px (-351655213/10000000000) (148926663/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4173232989/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5823842369/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (108541699/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3385468941/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp58 rp59 h1 h2
  have hx5r : (5567045739106324653/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56169383143981151/2560000000000000) := imul_nn (5567045739106324653/256000000000000000) (56169383143981151/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (47459/16384) (50653/16384) hx5r (by norm_num)
  have hd5 := dtrig _ (1533/512) (1597/16384) (by norm_num) hx5
  have hc5r : (-10034692197/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9701290867/10000000000) := cos_encl2 _ (1533/512) (isub (-10034692197/10000000000) (-9701290867/10000000000) (imul_py (-123643579/125000000) (-1230562093/1250000000) pt33.1 hd5.1 (by norm_num)) (imul_px (-143205877/10000000000) (143205877/10000000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (62256157/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2433337173/10000000000) := sin_encl2 _ (1533/512) (iadd (62256157/1250000000) (2433337173/10000000000) (imul_nn (365550883/2500000000) (1469182897/10000000000) pt33.2 hd5.1 (by norm_num)) (imul_nx (-241038569/2500000000) (241038569/2500000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-10034692197/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9701290867/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (62256157/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2433337173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-245417527/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1940256901/10000000000) := imul_px (-245417527/1000000000) (-1940256901/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (19921957/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (595118993/10000000000) := imul_nn (19921957/2000000000) (595118993/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1719057719/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (970896367/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1836276969/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1990293967/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp61 rp62 h1 h2
  have hx6r : (6197696004056611539/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (125064810952180361/5120000000000000) := imul_nn (6197696004056611539/256000000000000000) (125064810952180361/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (702571/131072) (731029/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (175/32) (14229/131072) (by norm_num) hx6
  have hc6r : (6032764773/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3826190399/5000000000) := cos_encl2 _ (175/32) (isub (6032764773/10000000000) (3826190399/5000000000) (imul_nn (1364470663/2000000000) (107231129/156250000) pt36.1 hd6.1 (by norm_num)) (imul_nx (-394794271/5000000000) (394794271/5000000000) pt36.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8018397273/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1297101589/2000000000) := sin_encl2 _ (175/32) (iadd (-8018397273/10000000000) (-1297101589/2000000000) (imul_py (-7273381777/10000000000) (-7230523441/10000000000) pt36.2 hd6.1 (by norm_num)) (imul_px (-93126937/1250000000) (93126937/1250000000) pt36.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (6032764773/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3826190399/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8018397273/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1297101589/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (251364959/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (79778247/500000000) := imul_nn (251364959/2500000000) (79778247/500000000) hp6 hc6 (by norm_num)
  have hi6 : (-1671881457/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1080916959/10000000000) := imul_px (-1671881457/10000000000) (-1080916959/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (544903511/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (684893801/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (20549439/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (115986839/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3056747/16777216) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7r : (6730903205579096961/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (169780660505153799/6400000000000000) := imul_nn (6730903205579096961/256000000000000000) (169780660505153799/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1216187/1048576) (1463621/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2617/2048) (123717/1048576) (by norm_num) hx7
  have hc7r : (1738228107/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4017500747/10000000000) := cos_encl2 _ (2617/2048) (isub (1738228107/10000000000) (4017500747/10000000000) (imul_nn (2867814027/10000000000) (2887914827/10000000000) pt39.1 hd7.1 (by norm_num)) (imul_px (-882489/7812500) (882489/7812500) pt39.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9166549963/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2478663231/2500000000) := sin_encl2 _ (2617/2048) (iadd (9166549963/10000000000) (2478663231/2500000000) (imul_nn (9507282689/10000000000) (4786960099/5000000000) pt39.2 hd7.1 (by norm_num)) (imul_px (-170366363/5000000000) (170366363/5000000000) pt39.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1738228107/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (4017500747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9166549963/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2478663231/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (124159039/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (731973849/10000000000) := imul_nn (124159039/5000000000) (731973849/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (654752983/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (451603317/2500000000) := imul_nn (654752983/5000000000) (451603317/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2972835633/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6211124257/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (736950739/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4706084243/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (339959/2097152) := rpow_mid 8 (by norm_num) rp66 rp67 h1 h2
  have hx8r : (7192788292667318559/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (725725098046573723/25600000000000000) := imul_nn (7192788292667318559/256000000000000000) (725725098046573723/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3107755/1048576) (3372117/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (791/256) (132181/1048576) (by norm_num) hx8
  have hc8r : (-10051817571/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9842062651/10000000000) := cos_encl2 _ (791/256) (isub (-10051817571/10000000000) (-9842062651/10000000000) (imul_py (-9986613243/10000000000) (-9907266979/10000000000) pt42.1 hd8.1 (by norm_num)) (imul_px (-8150541/1250000000) (8150541/1250000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1864351/25000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (355229369/2000000000) := sin_encl2 _ (791/256) (iadd (-1864351/25000000) (355229369/2000000000) (imul_nn (256574173/5000000000) (517258099/10000000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-629444373/5000000000) (629444373/5000000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10051817571/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9842062651/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1864351/25000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (355229369/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1629450727/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-615128329/5000000000) := imul_px (-1629450727/10000000000) (-615128329/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-12088831/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (287922433/10000000000) := imul_px (-12088831/1000000000) (287922433/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (671692453/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4980867599/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (84563323/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1248501669/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-12452169/200000000) (0) hM hS8 (by norm_num)
  have e2 := imul_nn (18281533391/10000000000) (34041178319/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1629450727/1250000000) (-615128329/625000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (36986553/80000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (29120151687/5000000000) := iadd (36986553/80000000) (29120151687/5000000000) (iadd (17658924941/10000000000) (34041178319/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9075719511/5000000000) (13580646813/2000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-124850167/2000000000) (0) hM hI8 (by norm_num)
  have f3 := icmul (-12088831/125000000) (287922433/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (7924029779/5000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (3474729569/500000000) := isub (7924029779/5000000000) (3474729569/500000000) (isub (9075719511/5000000000) (685274849/100000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (203681341/10000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-103002979/625000000) (122662267/312500000) hT hi8 (by norm_num)
  have hY := iadd (-103002979/625000000) (825774777/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-277674953/125000000) (-16622881953/10000000000) hT hr8 (by norm_num)
  have v2 := imul_nx (-7198061/2000000000) (15111039/10000000000) hM hi8 (by norm_num)
  have hYI := isub (-22229107279/10000000000) (-129585091/78125000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-929892883301/5000000000) (-1825665435791/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10377/1024) (1745/128) hT h2s (by norm_num)
  have g1 := imul_nx (112301852883/5000000000) (151521463473/5000000000) hw hr8 (by norm_num)
  have g2 := imul_px (-103002979/625000000) (122662267/312500000) hwi hi8 (by norm_num)
  have hZ := iadd (111477829051/5000000000) (30696811949/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-277674953/125000000) (-1558395183/1250000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (-26773702139/5000000000) (22482635829/10000000000) hw hi8 (by norm_num)
  have hZI := isub (-44696632069/10000000000) (20540121407/5000000000) g3 g4 (by norm_num)
  have hPR2 : (4881336953/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (12452382357/2000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2959489433/1250000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (10129633027/1250000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4881336953/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2959489433/1250000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (7/8) (1) (1745/128) (339959/2097152) (4881336953/10000000000) (2959489433/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (25/32)) (h3 : (1745/128) ≤ t) (h4 : t ≤ (7011/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1745/128) ≤ t ∧ t ≤ (7011/512) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-7/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp69 rp70 h1 h2
  have hx2r : (120954183007547943/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2429827441456003587/256000000000000000) := imul_nn (120954183007547943/12800000000000000) (2429827441456003587/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (415021/131072) (420563/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (51/16) (2771/131072) (by norm_num) hx2
  have hc2r : (-9999166317/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977530173/10000000000) := cos_encl2 _ (51/16) (isub (-9999166317/10000000000) (-9977530173/10000000000) (imul_py (-9989464429/10000000000) (-9987232061/10000000000) pt68.1 hd2.1 (by norm_num)) (imul_nx (-18949/19531250) (18949/19531250) pt68.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-670100023/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-247621887/10000000000) := sin_encl2 _ (51/16) (iadd (-670100023/10000000000) (-247621887/10000000000) (imul_py (-458912233/10000000000) (-458809677/10000000000) pt68.2 hd2.1 (by norm_num)) (imul_nx (-21118779/1000000000) (21118779/1000000000) pt68.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9999166317/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9977530173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-670100023/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-247621887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5945541463/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5805548363/10000000000) := imul_px (-5945541463/10000000000) (-5805548363/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-79688793/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-144081833/10000000000) := imul_px (-79688793/2000000000) (-144081833/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4054458537/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4194451637/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-79688793/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-144081833/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp72 rp73 h1 h2
  have hx3r : (191707844372422561/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7702370755858351989/512000000000000000) := imul_nn (191707844372422561/12800000000000000) (7702370755858351989/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (78983/32768) (81177/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (5005/2048) (1097/32768) (by norm_num) hx3
  have hc3r : (-1969505349/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297741741/400000000) := cos_encl2 _ (5005/2048) (isub (-1969505349/2500000000) (-297741741/400000000) (imul_py (-7662929541/10000000000) (-382931769/500000000) pt71.1 hd3.1 (by norm_num)) (imul_px (-43018371/2000000000) (43018371/2000000000) pt71.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6164775001/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (668145119/1000000000) := sin_encl2 _ (5005/2048) (iadd (6164775001/10000000000) (668145119/1000000000) (imul_nn (1284262579/2000000000) (401557081/625000000) pt71.2 hd3.1 (by norm_num)) (imul_nx (-128268947/5000000000) (128268947/5000000000) pt71.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1969505349/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-297741741/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6164775001/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (668145119/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3456020999/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3155212567/10000000000) := imul_px (-3456020999/10000000000) (-3155212567/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (32664509/125000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (183193489/625000000) := imul_nn (32664509/125000000) (183193489/625000000) hp3 hs3 (by norm_num)
  have hS3 : (299218769/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (103923907/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (442943351/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2787013991/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp75 rp76 h1 h2
  have hx4r : (241908366015258171/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485965488290889429/25600000000000000) := imul_nn (241908366015258171/12800000000000000) (485965488290889429/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (51529/1048576) (139959/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (187/2048) (44215/1048576) (by norm_num) hx4
  have hc4r : (495552059/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9996791011/10000000000) := cos_encl2 _ (187/2048) (isub (495552059/500000000) (9996791011/10000000000) (imul_nn (9949489533/10000000000) (4979171329/5000000000) pt74.1 hd4.1 (by norm_num)) (imul_px (-38448353/10000000000) (38448353/10000000000) pt74.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (245548263/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (16646603/125000000) := sin_encl2 _ (187/2048) (iadd (245548263/5000000000) (16646603/125000000) (imul_nn (28468971/312500000) (455908847/5000000000) pt74.2 hd4.1 (by norm_num)) (imul_px (-209955273/5000000000) (209955273/5000000000) pt74.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (495552059/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9996791011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (245548263/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (16646603/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3355519171/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3534400787/10000000000) := imul_nn (3355519171/10000000000) (3534400787/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (41566869/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (18833489/400000000) := imul_nn (41566869/2500000000) (18833489/400000000) hp4 hs4 (by norm_num)
  have hS4 : (3953956709/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4573639857/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2380984231/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (203615701/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp78 rp79 h1 h2
  have hx5r : (561693831439175283/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1128376920408171489/51200000000000000) := imul_nn (561693831439175283/25600000000000000) (1128376920408171489/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (810343/262144) (835993/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6431/2048) (12825/262144) (by norm_num) hx5
  have hc5r : (-39065241/39062500) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9987309579/10000000000) := cos_encl2 _ (6431/2048) (isub (-39065241/39062500) (-9987309579/10000000000) (imul_py (-4999994701/5000000000) (-9988021873/10000000000) pt77.1 hd5.1 (by norm_num)) (imul_px (-356147/5000000000) (356147/5000000000) pt77.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-474692487/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (80607/1600000) := sin_encl2 _ (6431/2048) (iadd (-474692487/10000000000) (80607/1600000) (imul_nn (14541919/10000000000) (909959/625000000) pt77.2 hd5.1 (by norm_num)) (imul_nx (-244617203/5000000000) (244617203/5000000000) pt77.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-39065241/39062500) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9987309579/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-474692487/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (80607/1600000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2990908671/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2840390111/10000000000) := imul_px (-2990908671/10000000000) (-2840390111/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-70983113/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (75334769/5000000000) := imul_px (-70983113/5000000000) (75334769/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (481524019/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (866624873/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (447803601/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1704260377/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp81 rp82 h1 h2
  have hx6r : (625324054760265229/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2512405127752826679/102400000000000000) := imul_nn (625324054760265229/25600000000000000) (2512405127752826679/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5847951/1048576) (5961841/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11533/2048) (56945/1048576) (by norm_num) hx6
  have hc6r : (7608528111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1034894467/1250000000) := cos_encl2 _ (11533/2048) (isub (7608528111/10000000000) (1034894467/1250000000) (imul_nn (793798051/1000000000) (7949703337/10000000000) pt80.1 hd6.1 (by norm_num)) (imul_nx (-329452399/10000000000) (329452399/10000000000) pt80.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1624551871/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-45006503/80000000) := sin_encl2 _ (11533/2048) (iadd (-1624551871/2500000000) (-45006503/80000000) (imul_py (-47394399/78125000) (-6057537287/10000000000) pt80.2 hd6.1 (by norm_num)) (imul_px (-107931103/2500000000) (107931103/2500000000) pt80.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (7608528111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1034894467/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1624551871/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-45006503/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1876591611/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (539899411/2500000000) := imul_nn (1876591611/10000000000) (539899411/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-847520811/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1387568409/10000000000) := imul_px (-847520811/5000000000) (-1387568409/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2839639649/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (389284739/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (543976383/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (404190469/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp84 rp85 h1 h2
  have hx7r : (679122642019978271/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3410694013758261561/128000000000000000) := imul_nn (679122642019978271/25600000000000000) (3410694013758261561/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1463271/1048576) (1587225/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2979/2048) (61977/1048576) (by norm_num) hx7
  have hc7r : (570353503/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (873261797/5000000000) := cos_encl2 _ (2979/2048) (isub (570353503/10000000000) (873261797/5000000000) (imul_nn (1157425911/10000000000) (579725593/5000000000) pt83.1 hd7.1 (by norm_num)) (imul_px (-73384051/1250000000) (73384051/1250000000) pt83.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (78773409/80000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1000108659/1000000000) := sin_encl2 _ (2979/2048) (iadd (78773409/80000000) (1000108659/1000000000) (imul_nn (19830413/20000000) (1986511243/2000000000) pt83.2 hd7.1 (by norm_num)) (imul_px (-548243/80000000) (548243/80000000) pt83.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (570353503/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (873261797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (78773409/80000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1000108659/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (124712781/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (202918299/5000000000) := imul_nn (124712781/10000000000) (202918299/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1076530923/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1161967399/5000000000) := imul_nn (1076530923/5000000000) (1161967399/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (296435243/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1074670997/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2697038229/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4344887143/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp87 rp88 h1 h2
  have hx8r : (725725098045936449/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14578964648723576997/512000000000000000) := imul_nn (725725098045936449/25600000000000000) (14578964648723576997/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (421503/131072) (438017/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (6715/2048) (8257/131072) (by norm_num) hx8
  have hc8r : (-499608799/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9800181193/10000000000) := cos_encl2 _ (6715/2048) (isub (-499608799/500000000) (-9800181193/10000000000) (imul_py (-4953003273/5000000000) (-9886350627/10000000000) pt86.1 hd8.1 (by norm_num)) (imul_nx (-43084717/5000000000) (43084717/5000000000) pt86.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1991895473/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-741105503/10000000000) := sin_encl2 _ (6715/2048) (iadd (-1991895473/10000000000) (-741105503/10000000000) (imul_py (-1367857569/10000000000) (-1365143407/10000000000) pt86.2 hd8.1 (by norm_num)) (imul_nx (-39002369/625000000) (39002369/625000000) pt86.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-499608799/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9800181193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1991895473/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-741105503/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-210059791/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-965305419/5000000000) := imul_px (-210059791/1000000000) (-965305419/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-209372387/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1140593/78125000) := imul_px (-209372387/5000000000) (-1140593/78125000) hp8 hs8 (by norm_num)
  have hS8 : (21593863/250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (47361463/200000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (455658691/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4198891239/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp90 rp91 h1 h2
  have hx9r : (191707844372503529/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15404741511710485221/512000000000000000) := imul_nn (191707844372503529/6400000000000000) (15404741511710485221/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5055821/1048576) (5195443/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10011/2048) (69811/1048576) (by norm_num) hx9
  have hc9r : (272380233/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (601103563/2500000000) := cos_encl2 _ (10011/2048) (isub (272380233/2500000000) (601103563/2500000000) (imul_nn (1745029589/10000000000) (349781119/2000000000) pt89.1 hd9.1 (by norm_num)) (imul_nx (-655508657/10000000000) (655508657/10000000000) pt89.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1245289451/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2426905273/2500000000) := sin_encl2 _ (10011/2048) (iadd (-1245289451/1250000000) (-2426905273/2500000000) (imul_py (-4922939397/5000000000) (-4912028953/5000000000) pt89.2 hd9.1 (by norm_num)) (imul_px (-58218407/5000000000) (58218407/5000000000) pt89.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (272380233/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (601103563/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1245289451/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2426905273/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (978821/50000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (92546013/2000000000) := imul_nn (978821/50000000) (92546013/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-479312471/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-872128579/5000000000) := imul_px (-479312471/2500000000) (-872128579/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (827749/7812500) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (566160643/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (361043571/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2454634081/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-176925201/2500000000) (-5794243/250000000) hM hS9 (by norm_num)
  have e2 := imul_nn (4922039307/10000000000) (16806093303/5000000000) hT hI9 (by norm_num)
  have e3 := icmul (8809389/50000000) (832914117/2000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (5976216303/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (37544987471/10000000000) := iadd (5976216303/10000000000) (37544987471/10000000000) (iadd (4214338503/10000000000) (16690208443/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (288884401/200000000) (38763205743/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-613658521/10000000000) (-78978281/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-4313812239/2500000000) (-7849157211/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (30221512753/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (2831605661/500000000) := isub (30221512753/10000000000) (2831605661/500000000) (isub (14523198331/10000000000) (4922108033/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (25/32) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-115682517/10000000000) (-21411709/5000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-13126795837/5000000000) (-11889565393/5000000000) hT hi9 (by norm_num)
  have hY := iadd (-26369274191/10000000000) (-5955488551/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (333602079/1250000000) (3168164537/5000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (381556253/10000000000) (479312471/10000000000) hM hi9 (by norm_num)
  have hYI := isub (2189504161/10000000000) (5954772821/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-25/128) (-21/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-187703403473/1000000000) (-1860176391601/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1745/256) (15405029297/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-8685600809/1000000000) (-9103898579/2500000000) hw hr9 (by norm_num)
  have g2 := imul_px (-14767645317/10000000000) (-11889565393/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-101623653407/10000000000) (-48305159709/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (333602079/2500000000) (222761569/625000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (324462598619/10000000000) (44984291067/1250000000) hw hi9 (by norm_num)
  have hZI := isub (-17926996011/500000000) (-64179682703/2000000000) g3 g4 (by norm_num)
  have hPR2 : (16946233651/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (5028235457/1000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4784862453/2000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (26283039767/5000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (16946233651/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4784862453/2000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (3/4) (25/32) (7011/512) (3228779/16777216) (16946233651/10000000000) (4784862453/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (25/32) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (1745/128) ≤ t) (h4 : t ≤ (7011/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1745/128) ≤ t ∧ t ≤ (7011/512) := ⟨h3, h4⟩
  have hM : (-7/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4881017/8388608) := rpow_mid 2 (by norm_num) rp92 rp93 h1 h2
  have hx2r : (120954183007547943/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2429827441456003587/256000000000000000) := imul_nn (120954183007547943/12800000000000000) (2429827441456003587/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (415021/131072) (420563/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (51/16) (2771/131072) (by norm_num) hx2
  have hc2r : (-9999166317/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977530173/10000000000) := cos_encl2 _ (51/16) (isub (-9999166317/10000000000) (-9977530173/10000000000) (imul_py (-9989464429/10000000000) (-9987232061/10000000000) pt68.1 hd2.1 (by norm_num)) (imul_nx (-18949/19531250) (18949/19531250) pt68.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-670100023/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-247621887/10000000000) := sin_encl2 _ (51/16) (iadd (-670100023/10000000000) (-247621887/10000000000) (imul_py (-458912233/10000000000) (-458809677/10000000000) pt68.2 hd2.1 (by norm_num)) (imul_nx (-21118779/1000000000) (21118779/1000000000) pt68.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9999166317/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9977530173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-670100023/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-247621887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-29090703/50000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5681147523/10000000000) := imul_px (-29090703/50000000) (-5681147523/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-389906121/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-140994459/10000000000) := imul_px (-389906121/10000000000) (-140994459/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (20909297/50000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4318852477/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-389906121/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-140994459/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7111629/16777216) := rpow_mid 3 (by norm_num) rp94 rp95 h1 h2
  have hx3r : (191707844372422561/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7702370755858351989/512000000000000000) := imul_nn (191707844372422561/12800000000000000) (7702370755858351989/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (78983/32768) (81177/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (5005/2048) (1097/32768) (by norm_num) hx3
  have hc3r : (-1969505349/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297741741/400000000) := cos_encl2 _ (5005/2048) (isub (-1969505349/2500000000) (-297741741/400000000) (imul_py (-7662929541/10000000000) (-382931769/500000000) pt71.1 hd3.1 (by norm_num)) (imul_px (-43018371/2000000000) (43018371/2000000000) pt71.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6164775001/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (668145119/1000000000) := sin_encl2 _ (5005/2048) (iadd (6164775001/10000000000) (668145119/1000000000) (imul_nn (1284262579/2000000000) (401557081/625000000) pt71.2 hd3.1 (by norm_num)) (imul_nx (-128268947/5000000000) (128268947/5000000000) pt71.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1969505349/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-297741741/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6164775001/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (668145119/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1669691963/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3048726943/10000000000) := imul_px (-1669691963/5000000000) (-3048726943/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (78905277/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (354021803/1250000000) := imul_nn (78905277/312500000) (354021803/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (421237737/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (635062767/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2135062743/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (538235993/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2840081/8388608) := rpow_mid 4 (by norm_num) rp96 rp97 h1 h2
  have hx4r : (241908366015258171/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485965488290889429/25600000000000000) := imul_nn (241908366015258171/12800000000000000) (485965488290889429/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (51529/1048576) (139959/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (187/2048) (44215/1048576) (by norm_num) hx4
  have hc4r : (495552059/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9996791011/10000000000) := cos_encl2 _ (187/2048) (isub (495552059/500000000) (9996791011/10000000000) (imul_nn (9949489533/10000000000) (4979171329/5000000000) pt74.1 hd4.1 (by norm_num)) (imul_px (-38448353/10000000000) (38448353/10000000000) pt74.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (245548263/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (16646603/125000000) := sin_encl2 _ (187/2048) (iadd (245548263/5000000000) (16646603/125000000) (imul_nn (28468971/312500000) (455908847/5000000000) pt74.2 hd4.1 (by norm_num)) (imul_px (-209955273/5000000000) (209955273/5000000000) pt74.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (495552059/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9996791011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (245548263/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (16646603/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (160662809/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (676910787/2000000000) := imul_nn (160662809/500000000) (676910787/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (159218281/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (450875291/10000000000) := imul_nn (159218281/10000000000) (450875291/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2027865827/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4654679469/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (35848141/156250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (392756907/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1192861/4194304) := rpow_mid 5 (by norm_num) rp98 rp99 h1 h2
  have hx5r : (561693831439175283/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1128376920408171489/51200000000000000) := imul_nn (561693831439175283/25600000000000000) (1128376920408171489/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (810343/262144) (835993/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6431/2048) (12825/262144) (by norm_num) hx5
  have hc5r : (-39065241/39062500) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9987309579/10000000000) := cos_encl2 _ (6431/2048) (isub (-39065241/39062500) (-9987309579/10000000000) (imul_py (-4999994701/5000000000) (-9988021873/10000000000) pt77.1 hd5.1 (by norm_num)) (imul_px (-356147/5000000000) (356147/5000000000) pt77.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-474692487/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (80607/1600000) := sin_encl2 _ (6431/2048) (iadd (-474692487/10000000000) (80607/1600000) (imul_nn (14541919/10000000000) (909959/625000000) pt77.2 hd5.1 (by norm_num)) (imul_nx (-244617203/5000000000) (244617203/5000000000) pt77.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-39065241/39062500) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9987309579/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-474692487/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (80607/1600000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-284420181/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1350532727/5000000000) := imul_px (-284420181/1000000000) (-1350532727/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2700053/200000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (8954941/625000000) := imul_px (-2700053/200000000) (8954941/625000000) hp5 hs5 (by norm_num)
  have hS5 : (302882461/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (390722803/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1079639187/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (410666789/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (4137991/16777216) := rpow_mid 6 (by norm_num) rp100 rp101 h1 h2
  have hx6r : (625324054760265229/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2512405127752826679/102400000000000000) := imul_nn (625324054760265229/25600000000000000) (2512405127752826679/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5847951/1048576) (5961841/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11533/2048) (56945/1048576) (by norm_num) hx6
  have hc6r : (7608528111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1034894467/1250000000) := cos_encl2 _ (11533/2048) (isub (7608528111/10000000000) (1034894467/1250000000) (imul_nn (793798051/1000000000) (7949703337/10000000000) pt80.1 hd6.1 (by norm_num)) (imul_nx (-329452399/10000000000) (329452399/10000000000) pt80.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1624551871/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-45006503/80000000) := sin_encl2 _ (11533/2048) (iadd (-1624551871/2500000000) (-45006503/80000000) (imul_py (-47394399/78125000) (-6057537287/10000000000) pt80.2 hd6.1 (by norm_num)) (imul_px (-107931103/2500000000) (107931103/2500000000) pt80.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (7608528111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1034894467/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1624551871/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-45006503/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (354880819/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2041999813/10000000000) := imul_nn (354880819/2000000000) (2041999813/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-400685133/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1312010057/10000000000) := imul_px (-400685133/2500000000) (-1312010057/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2985933939/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (998903457/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (278268921/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (394664851/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1834245/8388608) := rpow_mid 7 (by norm_num) rp102 rp103 h1 h2
  have hx7r : (679122642019978271/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3410694013758261561/128000000000000000) := imul_nn (679122642019978271/25600000000000000) (3410694013758261561/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1463271/1048576) (1587225/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2979/2048) (61977/1048576) (by norm_num) hx7
  have hc7r : (570353503/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (873261797/5000000000) := cos_encl2 _ (2979/2048) (isub (570353503/10000000000) (873261797/5000000000) (imul_nn (1157425911/10000000000) (579725593/5000000000) pt83.1 hd7.1 (by norm_num)) (imul_px (-73384051/1250000000) (73384051/1250000000) pt83.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (78773409/80000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1000108659/1000000000) := sin_encl2 _ (2979/2048) (iadd (78773409/80000000) (1000108659/1000000000) (imul_nn (19830413/20000000) (1986511243/2000000000) pt83.2 hd7.1 (by norm_num)) (imul_px (-548243/80000000) (548243/80000000) pt83.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (570353503/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (873261797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (78773409/80000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1000108659/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (5867751/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (381893179/10000000000) := imul_nn (5867751/500000000) (381893179/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1013018127/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1093414013/5000000000) := imul_nn (1013018127/5000000000) (1093414013/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (3103288959/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4377507007/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (161410881/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4160152281/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 8 (by norm_num) rp104 rp105 h1 h2
  have hx8r : (725725098045936449/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14578964648723576997/512000000000000000) := imul_nn (725725098045936449/25600000000000000) (14578964648723576997/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (421503/131072) (438017/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (6715/2048) (8257/131072) (by norm_num) hx8
  have hc8r : (-499608799/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9800181193/10000000000) := cos_encl2 _ (6715/2048) (isub (-499608799/500000000) (-9800181193/10000000000) (imul_py (-4953003273/5000000000) (-9886350627/10000000000) pt86.1 hd8.1 (by norm_num)) (imul_nx (-43084717/5000000000) (43084717/5000000000) pt86.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1991895473/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-741105503/10000000000) := sin_encl2 _ (6715/2048) (iadd (-1991895473/10000000000) (-741105503/10000000000) (imul_py (-1367857569/10000000000) (-1365143407/10000000000) pt86.2 hd8.1 (by norm_num)) (imul_nx (-39002369/625000000) (39002369/625000000) pt86.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-499608799/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9800181193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1991895473/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-741105503/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1968436303/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-90457189/500000000) := imul_px (-1968436303/10000000000) (-90457189/500000000) hp8 hc8 (by norm_num)
  have hi8 : (-7847979/200000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-136810369/10000000000) := imul_px (-7847979/200000000) (-136810369/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (70928291/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2568363227/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1095087573/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (502917739/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-35114341/625000000) (-212784873/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (29858247107/10000000000) (5509306669/1000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1968436303/1250000000) (-90457189/62500000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (13548927227/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (40407131577/10000000000) := iadd (13548927227/10000000000) (40407131577/10000000000) (iadd (29296417651/10000000000) (54880281817/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7735616737/5000000000) (35169520673/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-220026511/2500000000) (-410657839/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (-7847979/25000000) (-136810369/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (3395274853/2000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (39188818317/10000000000) := isub (3395274853/2000000000) (39188818317/10000000000) (isub (15881891313/10000000000) (36049626717/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (25/32) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (9/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (169607229/5000000000) (215297721/5000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-5373259841/10000000000) (-466277527/2500000000) hT hi8 (by norm_num)
  have hY := iadd (-5034045383/10000000000) (-717257333/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3369313213/1250000000) (-12331858969/5000000000) hT hr8 (by norm_num)
  have v2 := imul_nx (3206493/1250000000) (85837271/10000000000) hM hi8 (by norm_num)
  have hYI := isub (-1081613719/400000000) (-12344684941/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-91/512) (-75/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-46921456337/250000000) (-1860000610351/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (9585571289/1250000000) (42791748047/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (336500853501/10000000000) (184723796087/5000000000) hw hr8 (by norm_num)
  have g2 := imul_px (-3358287401/10000000000) (-262281109/2500000000) hwi hi8 (by norm_num)
  have hZ := iadd (3331425661/100000000) (184199233869/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3369313213/2000000000) (-693667067/500000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (3180842123/1250000000) (73647720797/10000000000) hw hi8 (by norm_num)
  have hZI := isub (-45247143431/5000000000) (-9830019581/2500000000) g3 g4 (by norm_num)
  have hPR2 : (17736419623/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (11690409577/2500000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1773650649/625000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (6537425707/1250000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (17736419623/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1773650649/625000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (25/32) (13/16) (7011/512) (1652537/8388608) (17736419623/10000000000) (1773650649/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

end RB2_G4x_c61
end EM

#print axioms EM.RB2_G4x_c61.tile0
#print axioms EM.RB2_G4x_c61.tile1
#print axioms EM.RB2_G4x_c61.tile2
#print axioms EM.RB2_G4x_c61.tile3
#print axioms EM.RB2_G4x_c61.tile4
#print axioms EM.RB2_G4x_c61.tile5
