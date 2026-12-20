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
namespace RB2_G4x_c62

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

theorem pt0 : ((-9961393227/10000000000) ≤ Real.cos (3307/1024) ∧ Real.cos (3307/1024) ≤ (-4980696613/5000000000)) ∧ ((-219465969/2500000000) ≤ Real.sin (3307/1024) ∧ Real.sin (3307/1024) ≤ (-7022911/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (25/32) 25 32 (9762029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 24 32 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4037630843/5000000000) ≤ Real.cos (2571/1024) ∧ Real.cos (2571/1024) ≤ (-1615052337/2000000000)) ∧ ((5898317447/10000000000) ≤ Real.sin (2571/1024) ∧ Real.sin (2571/1024) ≤ (737289681/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (25/32) 25 32 (888953/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 24 32 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((2461688721/2500000000) ≤ Real.cos (359/2048) ∧ Real.cos (359/2048) ≤ (1969350977/2000000000)) ∧ ((871983121/5000000000) ≤ Real.sin (359/2048) ∧ Real.sin (359/2048) ≤ (1743966243/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (25/32) 25 32 (5680157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 24 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2488440793/2500000000) ≤ Real.cos (6631/2048) ∧ Real.cos (6631/2048) ≤ (-9953763171/10000000000)) ∧ ((-960520029/10000000000) ≤ Real.sin (6631/2048) ∧ Real.sin (6631/2048) ≤ (-240130007/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (25/32) 25 32 (4771439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 24 32 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((267479809/312500000) ≤ Real.cos (11755/2048) ∧ Real.cos (11755/2048) ≤ (8559353889/10000000000)) ∧ ((-1034165577/2000000000) ≤ Real.sin (11755/2048) ∧ Real.sin (11755/2048) ≤ (-1292706971/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (25/32) 25 32 (2068993/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 24 32 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-14692977/10000000000) ≤ Real.cos (805/512) ∧ Real.cos (805/512) ≤ (-918311/625000000)) ∧ ((1999997841/2000000000) ≤ Real.sin (805/512) ∧ Real.sin (805/512) ≤ (4999994603/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (25/32) 25 32 (3668485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 24 32 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1931128649/2000000000) ≤ Real.cos (6973/2048) ∧ Real.cos (6973/2048) ≤ (-2413910811/2500000000)) ∧ ((-325205549/1250000000) ≤ Real.sin (6973/2048) ∧ Real.sin (6973/2048) ≤ (-2601644391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (25/32) 25 32 (3305069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 24 32 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1518659241/5000000000) ≤ Real.cos (10283/2048) ∧ Real.cos (10283/2048) ≤ (3037318483/10000000000)) ∧ ((-9527575581/10000000000) ≤ Real.sin (10283/2048) ∧ Real.sin (10283/2048) ≤ (-476378779/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (25/32) 25 32 (753629/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 9 (by norm_num) (3/4) 24 32 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1228880867/1250000000) ≤ Real.cos (377/2048) ∧ Real.cos (377/2048) ≤ (9831046937/10000000000)) ∧ ((1830441513/10000000000) ≤ Real.sin (377/2048) ∧ Real.sin (377/2048) ≤ (915220757/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (10845/65536) ≤ (((10:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (25/32) 25 32 (10845/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (745865/4194304) :=
  rpow_hi 10 (by norm_num) (3/4) 24 32 (745865/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (13/16) 26 32 (9552849/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((2:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (4881017/8388608) :=
  rpow_hi 2 (by norm_num) (25/32) 25 32 (4881017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (13/16) 26 32 (6871613/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (((3:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (7111629/16777216) :=
  rpow_hi 3 (by norm_num) (25/32) 25 32 (7111629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (13/16) 26 32 (5439337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((4:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (2840081/8388608) :=
  rpow_hi 4 (by norm_num) (25/32) 25 32 (2840081/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (13/16) 26 32 (2268697/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((5:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1192861/4194304) :=
  rpow_hi 5 (by norm_num) (25/32) 25 32 (1192861/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (13/16) 26 32 (3912657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((6:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (4137991/16777216) :=
  rpow_hi 6 (by norm_num) (25/32) 25 32 (4137991/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (13/16) 26 32 (3452053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((7:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1834245/8388608) :=
  rpow_hi 7 (by norm_num) (25/32) 25 32 (1834245/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (13/16) 26 32 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((8:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1652537/8388608) :=
  rpow_hi 8 (by norm_num) (25/32) 25 32 (1652537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (13/16) 26 32 (2814475/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((9:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (3014521/16777216) :=
  rpow_hi 9 (by norm_num) (25/32) 25 32 (3014521/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt43 : ((-9989464429/10000000000) ≤ Real.cos (51/16) ∧ Real.cos (51/16) ≤ (-2497366107/2500000000)) ∧ ((-458912233/10000000000) ≤ Real.sin (51/16) ∧ Real.sin (51/16) ≤ (-57364029/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp44 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 14 16 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((2:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4776427/8388608) :=
  rpow_hi 2 (by norm_num) (13/16) 13 16 (4776427/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt46 : ((-7662929541/10000000000) ≤ Real.cos (5005/2048) ∧ Real.cos (5005/2048) ≤ (-383146477/500000000)) ∧ ((1284982659/2000000000) ≤ Real.sin (5005/2048) ∧ Real.sin (5005/2048) ≤ (401557081/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp47 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 14 16 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((3:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3435809/8388608) :=
  rpow_hi 3 (by norm_num) (13/16) 13 16 (3435809/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt49 : ((9958342657/10000000000) ≤ Real.cos (187/2048) ∧ Real.cos (187/2048) ≤ (4979171329/5000000000)) ∧ ((911817693/10000000000) ≤ Real.sin (187/2048) ∧ Real.sin (187/2048) ≤ (455908847/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp50 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 14 16 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((4:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (2719671/8388608) :=
  rpow_hi 4 (by norm_num) (13/16) 13 16 (2719671/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt52 : ((-4999994701/5000000000) ≤ Real.cos (6431/2048) ∧ Real.cos (6431/2048) ≤ (-9999989401/10000000000)) ∧ ((14559343/10000000000) ≤ Real.sin (6431/2048) ∧ Real.sin (6431/2048) ≤ (909959/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp53 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 14 16 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((5:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4537399/16777216) :=
  rpow_hi 5 (by norm_num) (13/16) 13 16 (4537399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt55 : ((993712917/1250000000) ≤ Real.cos (11533/2048) ∧ Real.cos (11533/2048) ≤ (7949703337/10000000000)) ∧ ((-47394399/78125000) ≤ Real.sin (11533/2048) ∧ Real.sin (11533/2048) ≤ (-6066483071/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp56 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 14 16 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((6:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1956331/8388608) :=
  rpow_hi 6 (by norm_num) (13/16) 13 16 (1956331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt58 : ((231890237/2000000000) ≤ Real.cos (2979/2048) ∧ Real.cos (2979/2048) ≤ (579725593/5000000000)) ∧ ((4966278107/5000000000) ≤ Real.sin (2979/2048) ∧ Real.sin (2979/2048) ≤ (1986511243/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp59 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 14 16 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((7:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1726029/8388608) :=
  rpow_hi 7 (by norm_num) (13/16) 13 16 (1726029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt61 : ((-4953003273/5000000000) ≤ Real.cos (6715/2048) ∧ Real.cos (6715/2048) ≤ (-1981201309/2000000000)) ∧ ((-1367857569/10000000000) ≤ Real.sin (6715/2048) ∧ Real.sin (6715/2048) ≤ (-42745549/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp62 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (7/8) 14 16 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((8:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 8 (by norm_num) (13/16) 13 16 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (7/8) 14 16 (2453337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((9:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (175905/1048576) :=
  rpow_hi 9 (by norm_num) (13/16) 13 16 (175905/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-124113761/125000000) ≤ Real.cos (3339/1024) ∧ Real.cos (3339/1024) ≤ (-9929100879/10000000000)) ∧ ((-1188678141/10000000000) ≤ Real.sin (3339/1024) ∧ Real.sin (3339/1024) ≤ (-59433907/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-835889081/1000000000) ≤ Real.cos (1311/512) ∧ Real.cos (1311/512) ≤ (-8358890809/10000000000)) ∧ ((1372245979/2500000000) ≤ Real.sin (1311/512) ∧ Real.sin (1311/512) ≤ (5488983917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((9717450913/10000000000) ≤ Real.cos (61/256) ∧ Real.cos (61/256) ≤ (4858725457/5000000000)) ∧ ((236032789/1000000000) ≤ Real.sin (61/256) ∧ Real.sin (61/256) ≤ (2360327891/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-394271573/400000000) ≤ Real.cos (6781/2048) ∧ Real.cos (6781/2048) ≤ (-2464197331/2500000000)) ∧ ((-84316431/500000000) ≤ Real.sin (6781/2048) ∧ Real.sin (6781/2048) ≤ (-1686328619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((279752829/312500000) ≤ Real.cos (5961/1024) ∧ Real.cos (5961/1024) ≤ (8952090529/10000000000)) ∧ ((-2228232213/5000000000) ≤ Real.sin (5961/1024) ∧ Real.sin (5961/1024) ≤ (-178258577/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-89727367/1000000000) ≤ Real.cos (3401/2048) ∧ Real.cos (3401/2048) ≤ (-897273669/10000000000)) ∧ ((9959663647/10000000000) ≤ Real.sin (3401/2048) ∧ Real.sin (3401/2048) ≤ (311239489/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-374719521/400000000) ≤ Real.cos (3583/1024) ∧ Real.cos (3583/1024) ≤ (-1170998503/1250000000)) ∧ ((-3498685521/10000000000) ≤ Real.sin (3583/1024) ∧ Real.sin (3583/1024) ≤ (-43733569/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((496776389/1250000000) ≤ Real.cos (1311/256) ∧ Real.cos (1311/256) ≤ (3974211113/10000000000)) ∧ ((-9176363443/10000000000) ≤ Real.sin (1311/256) ∧ Real.sin (1311/256) ≤ (-4588181721/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-2475489161/2500000000) ≤ Real.cos (6721/2048) ∧ Real.cos (6721/2048) ≤ (-9901956643/10000000000)) ∧ ((-1396873161/10000000000) ≤ Real.sin (6721/2048) ∧ Real.sin (6721/2048) ≤ (-34921829/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-2134125387/2500000000) ≤ Real.cos (83/32) ∧ Real.cos (83/32) ≤ (-8536501547/10000000000)) ∧ ((5208468233/10000000000) ≤ Real.sin (83/32) ∧ Real.sin (83/32) ≤ (2604234117/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((9609798363/10000000000) ≤ Real.cos (287/1024) ∧ Real.cos (287/1024) ≤ (2402449591/2500000000)) ∧ ((691546067/2500000000) ≤ Real.sin (287/1024) ∧ Real.sin (287/1024) ≤ (2766184269/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-976379007/1000000000) ≤ Real.cos (215/64) ∧ Real.cos (215/64) ≤ (-9763790069/10000000000)) ∧ ((-1080324429/5000000000) ≤ Real.sin (215/64) ∧ Real.sin (215/64) ≤ (-2160648857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((1147545471/1250000000) ≤ Real.cos (12033/2048) ∧ Real.cos (12033/2048) ≤ (9180363769/10000000000)) ∧ ((-1982480837/5000000000) ≤ Real.sin (12033/2048) ∧ Real.sin (12033/2048) ≤ (-3964961673/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-185475369/1250000000) ≤ Real.cos (1761/1024) ∧ Real.cos (1761/1024) ≤ (-1483802951/10000000000)) ∧ ((9889303757/10000000000) ≤ Real.sin (1761/1024) ∧ Real.sin (1761/1024) ≤ (4944651879/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-456458991/500000000) ≤ Real.cos (7295/2048) ∧ Real.cos (7295/2048) ≤ (-9129179819/10000000000)) ∧ ((-4081430611/10000000000) ≤ Real.sin (7295/2048) ∧ Real.sin (7295/2048) ≤ (-408143061/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((1143592933/2500000000) ≤ Real.cos (83/16) ∧ Real.cos (83/16) ≤ (4574371733/10000000000)) ∧ ((-8892419427/10000000000) ≤ Real.sin (83/16) ∧ Real.sin (83/16) ≤ (-4446209713/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((9364598123/10000000000) ≤ Real.cos (367/1024) ∧ Real.cos (367/1024) ≤ (2341149531/2500000000)) ∧ ((219234303/625000000) ≤ Real.sin (367/1024) ∧ Real.sin (367/1024) ≤ (3507748849/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (25/32)) (h3 : (7011/512) ≤ t) (h4 : t ≤ (3521/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7011/512) ≤ t ∧ t ≤ (3521/256) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-7/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2429827441449623577/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1220285611377348257/128000000000000000) := imul_nn (2429827441449623577/256000000000000000) (1220285611377348257/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3364175/1048576) (3408561/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3307/1024) (22193/1048576) (by norm_num) hx2
  have hc2r : (-9979973123/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9940582213/10000000000) := cos_encl2 _ (3307/1024) (isub (-9979973123/10000000000) (-9940582213/10000000000) (imul_py (-9961393227/10000000000) (-9959162109/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2322487/1250000000) (2322487/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1088695709/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-666835421/10000000000) := sin_encl2 _ (3307/1024) (iadd (-1088695709/10000000000) (-666835421/10000000000) (imul_py (-219465969/2500000000) (-438833627/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-210831833/10000000000) (210831833/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9979973123/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9940582213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1088695709/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-666835421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2967064559/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5784049739/10000000000) := imul_px (-2967064559/5000000000) (-5784049739/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-161835629/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-97001593/2500000000) := imul_px (-161835629/2500000000) (-97001593/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (2032935441/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4215950261/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-161835629/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-97001593/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3851185377922792479/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3868213868403545479/256000000000000000) := imul_nn (3851185377922792479/256000000000000000) (3868213868403545479/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2597659/1048576) (2667749/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2571/1024) (35045/1048576) (by norm_num) hx3
  have hc3r : (-20680981/25000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3936810473/5000000000) := cos_encl2 _ (2571/1024) (isub (-20680981/25000000) (-3936810473/5000000000) (imul_py (-4037630843/5000000000) (-403537583/500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-98565357/5000000000) (98565357/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5625135751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (308410247/500000000) := sin_encl2 _ (2571/1024) (iadd (5625135751/10000000000) (308410247/500000000) (imul_nn (5895023243/10000000000) (737289681/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-67471873/2500000000) (67471873/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-20680981/25000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3936810473/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5625135751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (308410247/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-725805641/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3337516289/10000000000) := imul_px (-725805641/2000000000) (-3337516289/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2384415293/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2705939059/10000000000) := imul_nn (2384415293/10000000000) (2705939059/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (436842677/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (219608493/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1737072777/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2317932687/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4859654882902507269/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (244057122275313319/12800000000000000) := imul_nn (4859654882902507269/256000000000000000) (244057122275313319/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (34911/262144) (56993/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (359/2048) (11041/262144) (by norm_num) hx4
  have hc4r : (195291373/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4960103691/5000000000) := cos_encl2 _ (359/2048) (isub (195291373/200000000) (4960103691/5000000000) (imul_nn (9838021147/10000000000) (1969350977/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-73452497/10000000000) (73452497/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (663846533/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (107934629/500000000) := sin_encl2 _ (359/2048) (iadd (663846533/5000000000) (107934629/500000000) (imul_nn (1742419403/10000000000) (1743966243/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-414726337/10000000000) (414726337/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (195291373/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4960103691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (663846533/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (107934629/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (826482221/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1753662187/5000000000) := imul_nn (826482221/2500000000) (1753662187/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (44950873/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (76321339/1000000000) := imul_nn (44950873/1000000000) (76321339/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (3742771561/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2192879173/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2186581507/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3081146077/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11283769204068933837/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (566683088968359979/25600000000000000) := imul_nn (11283769204068933837/512000000000000000) (566683088968359979/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3343965/1048576) (3446179/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6631/2048) (51107/1048576) (by norm_num) hx5
  have hc5r : (-5000289187/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-395805009/400000000) := cos_encl2 _ (6631/2048) (isub (-5000289187/5000000000) (-395805009/400000000) (imul_py (-2488440793/2500000000) (-9941940427/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-23407601/5000000000) (23407601/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-722830403/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-474238377/10000000000) := sin_encl2 _ (6631/2048) (iadd (-722830403/5000000000) (-474238377/10000000000) (imul_py (-960520029/10000000000) (-479689577/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-485140777/10000000000) (485140777/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-5000289187/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-395805009/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-722830403/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-474238377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2990871789/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-351771611/1250000000) := imul_px (-2990871789/10000000000) (-351771611/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-216176803/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-134873359/10000000000) := imul_px (-216176803/5000000000) (-134873359/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (187974943/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (785792729/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1754227901/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1473136359/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12562025638751345331/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1261757018231023069/51200000000000000) := imul_nn (12562025638751345331/512000000000000000) (1261757018231023069/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1490381/262144) (1518899/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (11755/2048) (14259/262144) (by norm_num) hx6
  have hc6r : (826543087/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8840614703/10000000000) := cos_encl2 _ (11755/2048) (isub (826543087/1000000000) (8840614703/10000000000) (imul_nn (2136672921/2500000000) (8559353889/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-140630407/5000000000) (140630407/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2818201699/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4697602953/10000000000) := sin_encl2 _ (11755/2048) (iadd (-2818201699/5000000000) (-4697602953/10000000000) (imul_py (-1034165577/2000000000) (-2581589233/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-465575513/10000000000) (465575513/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (826543087/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8840614703/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2818201699/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4697602953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (10193061/50000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (46121057/200000000) := imul_nn (10193061/50000000) (46121057/200000000) hp6 hc6 (by norm_num)
  have hi6 : (-735121061/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1158631757/10000000000) := imul_px (-735121061/5000000000) (-1158631757/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (697627993/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (969409577/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (283985779/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1787640961/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13642776055020251169/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1712887408706723571/64000000000000000) := imul_nn (13642776055020251169/512000000000000000) (1712887408706723571/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1586813/1048576) (1710467/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (805/512) (61827/1048576) (by norm_num) hx7
  have hc7r : (-604320561/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (574960149/10000000000) := cos_encl2 _ (805/512) (isub (-604320561/10000000000) (574960149/10000000000) (imul_py (-14692977/10000000000) (-2933487/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-9212931/156250000) (9212931/156250000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9981739811/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000427773/5000000000) := sin_encl2 _ (805/512) (iadd (9981739811/10000000000) (5000427773/5000000000) (imul_nn (9982606151/10000000000) (4999994603/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-43317/500000000) (43317/500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-604320561/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (574960149/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9981739811/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (5000427773/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1404249/100000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (133602473/10000000000) := imul_px (-1404249/100000000) (133602473/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1091297351/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (232388111/1000000000) := imul_nn (1091297351/5000000000) (232388111/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (82815221/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4011240781/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2466580481/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4111522071/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14578964648710774911/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7321713668257839767/256000000000000000) := imul_nn (14578964648710774911/512000000000000000) (7321713668257839767/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3504127/1048576) (3636225/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6973/2048) (66049/1048576) (by norm_num) hx8
  have hc8r : (-1963903767/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9472612577/10000000000) := cos_encl2 _ (6973/2048) (isub (-1963903767/2000000000) (-9472612577/10000000000) (imul_py (-1931128649/2000000000) (-9636488167/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-16387559/1000000000) (16387559/1000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3209845973/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-198828161/1000000000) := sin_encl2 _ (6973/2048) (iadd (-3209845973/10000000000) (-198828161/1000000000) (imul_py (-325205549/1250000000) (-2596483191/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-608201581/10000000000) (608201581/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1963903767/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9472612577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3209845973/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-198828161/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2064301187/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-466520163/2500000000) := imul_px (-2064301187/10000000000) (-466520163/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-67478753/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-195843217/5000000000) := imul_px (-67478753/1000000000) (-195843217/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (117157177/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2145160129/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1791792951/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3719835637/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3851185377924419031/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7736427736803967831/256000000000000000) := imul_nn (3851185377924419031/128000000000000000) (7736427736803967831/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5194967/1048576) (5334825/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10283/2048) (69929/1048576) (by norm_num) hx9
  have hc9r : (2395175093/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (918176913/2500000000) := cos_encl2 _ (10283/2048) (isub (2395175093/10000000000) (918176913/2500000000) (imul_nn (1515282131/5000000000) (3037318483/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-635389169/10000000000) (635389169/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4865066403/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1162978933/1250000000) := sin_encl2 _ (10283/2048) (iadd (-4865066403/5000000000) (-1162978933/1250000000) (imul_py (-9527575581/10000000000) (-9506388689/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-8102289/400000000) (8102289/400000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2395175093/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (918176913/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4865066403/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1162978933/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (430363037/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (88351677/1250000000) := imul_nn (430363037/10000000000) (88351677/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-468141563/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-835852289/5000000000) := imul_px (-468141563/2500000000) (-835852289/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (508074461/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (570394709/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-80773301/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2048131059/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (10845/65536) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1614342408697469421/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4053701056217588349/128000000000000000) := imul_nn (1614342408697469421/51200000000000000) (4053701056217588349/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (59871/524288) (133153/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (377/2048) (36641/524288) (by norm_num) hx10
  have hc10r : (9679114099/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9958971299/10000000000) := cos_encl2 _ (377/2048) (isub (9679114099/10000000000) (9958971299/10000000000) (imul_nn (9807038461/10000000000) (9831046937/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-63962181/5000000000) (63962181/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (569453707/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2517505477/10000000000) := sin_encl2 _ (377/2048) (iadd (569453707/5000000000) (2517505477/10000000000) (imul_nn (1825971377/10000000000) (915220757/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-687063963/10000000000) (687063963/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9679114099/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9958971299/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (569453707/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2517505477/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1601714971/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1770984681/10000000000) := imul_nn (1601714971/10000000000) (1770984681/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (188468183/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (8953663/200000000) := imul_nn (188468183/10000000000) (8953663/200000000) hp10 hs10 (by norm_num)
  have hS10 : (2617863893/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2311479113/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (53847441/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2495814209/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1155739557/10000000000) (-286328863/5000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (737352361/5000000000) (34327194649/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (1601714971/1000000000) (1770984681/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (130688919/80000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (51464383733/10000000000) := iadd (130688919/80000000) (51464383733/10000000000) (iadd (63793033/2000000000) (33754536923/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (35847351081/10000000000) (63583734039/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-623953553/10000000000) (-4711651/2000000000) hM hI10 (by norm_num)
  have f3 := icmul (188468183/1000000000) (8953663/20000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (7848519459/2500000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (31161502881/5000000000) := isub (7848519459/2500000000) (31161502881/5000000000) (isub (4483863667/1250000000) (8025960949/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (25/32) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-442746171/10000000000) (-350375149/10000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (8064883/31250000) (246295683/400000000) hT hi10 (by norm_num)
  have hY := iadd (2138016389/10000000000) (2903508463/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (10966429357/5000000000) (24357957273/10000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-27980197/2500000000) (-8245483/2000000000) hM hi10 (by norm_num)
  have hYI := isub (21974086129/10000000000) (24469878061/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-25/128) (-21/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-946826248169/5000000000) (-1876721534729/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (7011/1024) (77365722657/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-41920369527/1250000000) (-300597297857/10000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (8064883/62500000) (3463533043/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-41759071867/1250000000) (-148566882407/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (10966429357/10000000000) (13701350967/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-84775631457/10000000000) (-8842557441/2500000000) hw hi10 (by norm_num)
  have hZI := isub (46336659121/10000000000) (12309622803/1250000000) g3 g4 (by norm_num)
  have hPR2 : (10648668287/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (47919260833/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (19545277631/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (52156604219/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10648668287/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (19545277631/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (3/4) (25/32) (3521/256) (745865/4194304) (10648668287/10000000000) (19545277631/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (25/32) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (7011/512) ≤ t) (h4 : t ≤ (3521/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7011/512) ≤ t ∧ t ≤ (3521/256) := ⟨h3, h4⟩
  have hM : (-7/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4881017/8388608) := rpow_mid 2 (by norm_num) rp27 rp28 h1 h2
  have hx2r : (2429827441449623577/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1220285611377348257/128000000000000000) := imul_nn (2429827441449623577/256000000000000000) (1220285611377348257/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3364175/1048576) (3408561/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3307/1024) (22193/1048576) (by norm_num) hx2
  have hc2r : (-9979973123/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9940582213/10000000000) := cos_encl2 _ (3307/1024) (isub (-9979973123/10000000000) (-9940582213/10000000000) (imul_py (-9961393227/10000000000) (-9959162109/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2322487/1250000000) (2322487/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1088695709/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-666835421/10000000000) := sin_encl2 _ (3307/1024) (iadd (-1088695709/10000000000) (-666835421/10000000000) (imul_py (-219465969/2500000000) (-438833627/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-210831833/10000000000) (210831833/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9979973123/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9940582213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1088695709/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-666835421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5806972799/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-566010957/1000000000) := imul_px (-5806972799/10000000000) (-566010957/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-316735641/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-379692201/10000000000) := imul_px (-316735641/5000000000) (-379692201/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4193027201/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (433989043/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-316735641/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-379692201/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7111629/16777216) := rpow_mid 3 (by norm_num) rp29 rp30 h1 h2
  have hx3r : (3851185377922792479/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3868213868403545479/256000000000000000) := imul_nn (3851185377922792479/256000000000000000) (3868213868403545479/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2597659/1048576) (2667749/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2571/1024) (35045/1048576) (by norm_num) hx3
  have hc3r : (-20680981/25000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3936810473/5000000000) := cos_encl2 _ (2571/1024) (isub (-20680981/25000000) (-3936810473/5000000000) (imul_py (-4037630843/5000000000) (-403537583/500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-98565357/5000000000) (98565357/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5625135751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (308410247/500000000) := sin_encl2 _ (2571/1024) (iadd (5625135751/10000000000) (308410247/500000000) (imul_nn (5895023243/10000000000) (737289681/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-67471873/2500000000) (67471873/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-20680981/25000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3936810473/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5625135751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (308410247/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3506552321/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-128995123/400000000) := imul_px (-3506552321/10000000000) (-128995123/400000000) hp3 hc3 (by norm_num)
  have hi3 : (71998231/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1307308231/5000000000) := imul_nn (71998231/312500000) (1307308231/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1072617/15625000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (223002471/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (167047211/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2234924261/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2840081/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (4859654882902507269/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (244057122275313319/12800000000000000) := imul_nn (4859654882902507269/256000000000000000) (244057122275313319/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (34911/262144) (56993/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (359/2048) (11041/262144) (by norm_num) hx4
  have hc4r : (195291373/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4960103691/5000000000) := cos_encl2 _ (359/2048) (isub (195291373/200000000) (4960103691/5000000000) (imul_nn (9838021147/10000000000) (1969350977/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-73452497/10000000000) (73452497/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (663846533/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (107934629/500000000) := sin_encl2 _ (359/2048) (iadd (663846533/5000000000) (107934629/500000000) (imul_nn (1742419403/10000000000) (1743966243/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-414726337/10000000000) (414726337/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (195291373/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4960103691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (663846533/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (107934629/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3165768357/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (52478523/156250000) := imul_nn (3165768357/10000000000) (52478523/156250000) hp4 hc4 (by norm_num)
  have hi4 : (107612759/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (365427839/5000000000) := imul_nn (107612759/2500000000) (365427839/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3852243237/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4473637827/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1050461573/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2965779939/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1192861/4194304) := rpow_mid 5 (by norm_num) rp33 rp34 h1 h2
  have hx5r : (11283769204068933837/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (566683088968359979/25600000000000000) := imul_nn (11283769204068933837/512000000000000000) (566683088968359979/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3343965/1048576) (3446179/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6631/2048) (51107/1048576) (by norm_num) hx5
  have hc5r : (-5000289187/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-395805009/400000000) := cos_encl2 _ (6631/2048) (isub (-5000289187/5000000000) (-395805009/400000000) (imul_py (-2488440793/2500000000) (-9941940427/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-23407601/5000000000) (23407601/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-722830403/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-474238377/10000000000) := sin_encl2 _ (6631/2048) (iadd (-722830403/5000000000) (-474238377/10000000000) (imul_py (-960520029/10000000000) (-479689577/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-485140777/10000000000) (485140777/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-5000289187/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-395805009/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-722830403/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-474238377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2844166737/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1338067109/5000000000) := imul_px (-2844166737/10000000000) (-1338067109/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-411146259/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-64128827/5000000000) := imul_px (-411146259/10000000000) (-64128827/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (2016153/20000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1797503609/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1689776887/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (567504457/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (4137991/16777216) := rpow_mid 6 (by norm_num) rp35 rp36 h1 h2
  have hx6r : (12562025638751345331/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1261757018231023069/51200000000000000) := imul_nn (12562025638751345331/512000000000000000) (1261757018231023069/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1490381/262144) (1518899/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (11755/2048) (14259/262144) (by norm_num) hx6
  have hc6r : (826543087/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8840614703/10000000000) := cos_encl2 _ (11755/2048) (isub (826543087/1000000000) (8840614703/10000000000) (imul_nn (2136672921/2500000000) (8559353889/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-140630407/5000000000) (140630407/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2818201699/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4697602953/10000000000) := sin_encl2 _ (11755/2048) (iadd (-2818201699/5000000000) (-4697602953/10000000000) (imul_py (-1034165577/2000000000) (-2581589233/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-465575513/10000000000) (465575513/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (826543087/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8840614703/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2818201699/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4697602953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1927602049/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (272560001/1250000000) := imul_nn (1927602049/10000000000) (272560001/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-139018217/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-34235621/312500000) := imul_px (-139018217/1000000000) (-34235621/312500000) hp6 hs6 (by norm_num)
  have hS6 : (2935678549/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3977983617/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (299594717/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1741982413/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1834245/8388608) := rpow_mid 7 (by norm_num) rp37 rp38 h1 h2
  have hx7r : (13642776055020251169/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1712887408706723571/64000000000000000) := imul_nn (13642776055020251169/512000000000000000) (1712887408706723571/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1586813/1048576) (1710467/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (805/512) (61827/1048576) (by norm_num) hx7
  have hc7r : (-604320561/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (574960149/10000000000) := cos_encl2 _ (805/512) (isub (-604320561/10000000000) (574960149/10000000000) (imul_py (-14692977/10000000000) (-2933487/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-9212931/156250000) (9212931/156250000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9981739811/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000427773/5000000000) := sin_encl2 _ (805/512) (iadd (9981739811/10000000000) (5000427773/5000000000) (imul_nn (9982606151/10000000000) (4999994603/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-43317/500000000) (43317/500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-604320561/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (574960149/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9981739811/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (5000427773/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-33035039/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (125720237/10000000000) := imul_px (-33035039/2500000000) (125720237/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (102691337/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1093388753/5000000000) := imul_nn (102691337/500000000) (1093388753/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2803538393/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2051851927/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2353421457/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3928759919/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 8 (by norm_num) rp39 rp40 h1 h2
  have hx8r : (14578964648710774911/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7321713668257839767/256000000000000000) := imul_nn (14578964648710774911/512000000000000000) (7321713668257839767/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3504127/1048576) (3636225/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6973/2048) (66049/1048576) (by norm_num) hx8
  have hc8r : (-1963903767/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9472612577/10000000000) := cos_encl2 _ (6973/2048) (isub (-1963903767/2000000000) (-9472612577/10000000000) (imul_py (-1931128649/2000000000) (-9636488167/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-16387559/1000000000) (16387559/1000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3209845973/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-198828161/1000000000) := sin_encl2 _ (6973/2048) (iadd (-3209845973/10000000000) (-198828161/1000000000) (imul_py (-325205549/1250000000) (-2596483191/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-608201581/10000000000) (608201581/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1963903767/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9472612577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3209845973/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-198828161/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-30225363/156250000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1748673599/10000000000) := imul_px (-30225363/156250000) (-1748673599/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-632332473/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-367042939/10000000000) := imul_px (-632332473/10000000000) (-367042939/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (869115161/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (471006051/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (215136123/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (178085849/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3014521/16777216) := rpow_mid 9 (by norm_num) rp41 rp42 h1 h2
  have hx9r : (3851185377924419031/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7736427736803967831/256000000000000000) := imul_nn (3851185377924419031/128000000000000000) (7736427736803967831/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5194967/1048576) (5334825/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10283/2048) (69929/1048576) (by norm_num) hx9
  have hc9r : (2395175093/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (918176913/2500000000) := cos_encl2 _ (10283/2048) (isub (2395175093/10000000000) (918176913/2500000000) (imul_nn (1515282131/5000000000) (3037318483/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-635389169/10000000000) (635389169/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4865066403/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1162978933/1250000000) := sin_encl2 _ (10283/2048) (iadd (-4865066403/5000000000) (-1162978933/1250000000) (imul_py (-9527575581/10000000000) (-9506388689/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-8102289/400000000) (8102289/400000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2395175093/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (918176913/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4865066403/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1162978933/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (50225559/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (82488763/1250000000) := imul_nn (50225559/1250000000) (82488763/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-109269059/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-195096441/1250000000) := imul_px (-109269059/625000000) (-195096441/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (1270919633/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3014940359/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-680399/250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (500236363/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-164879551/2500000000) (-238297431/10000000000) hM hS9 (by norm_num)
  have e2 := imul_px (-374325763/10000000000) (27520816159/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (452030031/1250000000) (742398867/1250000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (2582396281/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (1038178427/312500000) := iadd (2582396281/10000000000) (1038178427/312500000) (iadd (-1033843967/10000000000) (3410314841/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17403159271/10000000000) (5183400881/1250000000) hT hS9 (by norm_num)
  have f2 := imul_nx (-218853409/5000000000) (1488373/2500000000) hM hI9 (by norm_num)
  have f3 := icmul (-983421531/625000000) (-1755867969/1250000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (31444149531/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (28819829181/5000000000) := isub (31444149531/10000000000) (28819829181/5000000000) (isub (17397205779/10000000000) (20952456933/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (25/32) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (9/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-18044417/1250000000) (-37669169/5000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-24046022297/10000000000) (-4274441087/2000000000) hT hi9 (by norm_num)
  have hY := iadd (-24190377633/10000000000) (-21447543773/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5502053033/10000000000) (1134542713/1250000000) hT hr9 (by norm_num)
  have v2 := imul_nx (292644661/10000000000) (382441707/10000000000) hM hi9 (by norm_num)
  have hYI := isub (2559805663/5000000000) (8783697043/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-91/512) (-75/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-118342294693/625000000) (-1876545753479/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (19256286621/2500000000) (85961914063/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-62476220799/5000000000) (-37700223783/5000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-469648873/312500000) (-12021865557/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-69990602767/5000000000) (-87422313123/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3094904831/10000000000) (1134542713/2000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (292885918301/10000000000) (165518735117/5000000000) hw hi9 (by norm_num)
  have hZI := isub (-327942565403/10000000000) (-1121926581/39062500) g3 g4 (by norm_num)
  have hPR2 : (12010045893/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (44507432619/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (24015795773/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (26210235587/5000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12010045893/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (24015795773/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (25/32) (13/16) (3521/256) (3014521/16777216) (12010045893/10000000000) (24015795773/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (1745/128) ≤ t) (h4 : t ≤ (7011/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1745/128) ≤ t ∧ t ≤ (7011/512) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp44 rp45 h1 h2
  have hx2r : (120954183007547943/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2429827441456003587/256000000000000000) := imul_nn (120954183007547943/12800000000000000) (2429827441456003587/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (415021/131072) (420563/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (51/16) (2771/131072) (by norm_num) hx2
  have hc2r : (-9999166317/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977530173/10000000000) := cos_encl2 _ (51/16) (isub (-9999166317/10000000000) (-9977530173/10000000000) (imul_py (-9989464429/10000000000) (-9987232061/10000000000) pt43.1 hd2.1 (by norm_num)) (imul_nx (-18949/19531250) (18949/19531250) pt43.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-670100023/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-247621887/10000000000) := sin_encl2 _ (51/16) (iadd (-670100023/10000000000) (-247621887/10000000000) (imul_py (-458912233/10000000000) (-458809677/10000000000) pt43.2 hd2.1 (by norm_num)) (imul_nx (-21118779/1000000000) (21118779/1000000000) pt43.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9999166317/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9977530173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-670100023/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-247621887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5693469999/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-10625557/19531250) := imul_px (-5693469999/10000000000) (-10625557/19531250) hp2 hc2 (by norm_num)
  have hi2 : (-381551247/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-33754187/2500000000) := imul_px (-381551247/10000000000) (-33754187/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (4306530001/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8905693/19531250) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-381551247/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-33754187/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3r : (191707844372422561/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7702370755858351989/512000000000000000) := imul_nn (191707844372422561/12800000000000000) (7702370755858351989/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (78983/32768) (81177/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (5005/2048) (1097/32768) (by norm_num) hx3
  have hc3r : (-1969505349/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297741741/400000000) := cos_encl2 _ (5005/2048) (isub (-1969505349/2500000000) (-297741741/400000000) (imul_py (-7662929541/10000000000) (-382931769/500000000) pt46.1 hd3.1 (by norm_num)) (imul_px (-43018371/2000000000) (43018371/2000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6164775001/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (668145119/1000000000) := sin_encl2 _ (5005/2048) (iadd (6164775001/10000000000) (668145119/1000000000) (imul_nn (1284262579/2000000000) (401557081/625000000) pt46.2 hd3.1 (by norm_num)) (imul_nx (-128268947/5000000000) (128268947/5000000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1969505349/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-297741741/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6164775001/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (668145119/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3226682761/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1423208317/5000000000) := imul_px (-3226682761/10000000000) (-1423208317/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (235741459/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2736591117/10000000000) := imul_nn (235741459/1000000000) (2736591117/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (26996181/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (856649091/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1975863343/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2601574369/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp50 rp51 h1 h2
  have hx4r : (241908366015258171/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485965488290889429/25600000000000000) := imul_nn (241908366015258171/12800000000000000) (485965488290889429/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (51529/1048576) (139959/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (187/2048) (44215/1048576) (by norm_num) hx4
  have hc4r : (495552059/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9996791011/10000000000) := cos_encl2 _ (187/2048) (isub (495552059/500000000) (9996791011/10000000000) (imul_nn (9949489533/10000000000) (4979171329/5000000000) pt49.1 hd4.1 (by norm_num)) (imul_px (-38448353/10000000000) (38448353/10000000000) pt49.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (245548263/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (16646603/125000000) := sin_encl2 _ (187/2048) (iadd (245548263/5000000000) (16646603/125000000) (imul_nn (28468971/312500000) (455908847/5000000000) pt49.2 hd4.1 (by norm_num)) (imul_px (-209955273/5000000000) (209955273/5000000000) pt49.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (495552059/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9996791011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (245548263/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (16646603/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (46040139/156250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3241060091/10000000000) := imul_nn (46040139/156250000) (3241060091/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (146003807/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (431759677/10000000000) := imul_nn (146003807/10000000000) (431759677/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (503302017/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4954358273/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (42437343/200000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1516667023/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp53 rp54 h1 h2
  have hx5r : (561693831439175283/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1128376920408171489/51200000000000000) := imul_nn (561693831439175283/25600000000000000) (1128376920408171489/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (810343/262144) (835993/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6431/2048) (12825/262144) (by norm_num) hx5
  have hc5r : (-39065241/39062500) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9987309579/10000000000) := cos_encl2 _ (6431/2048) (isub (-39065241/39062500) (-9987309579/10000000000) (imul_py (-4999994701/5000000000) (-9988021873/10000000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-356147/5000000000) (356147/5000000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-474692487/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (80607/1600000) := sin_encl2 _ (6431/2048) (iadd (-474692487/10000000000) (80607/1600000) (imul_nn (14541919/10000000000) (909959/625000000) pt52.2 hd5.1 (by norm_num)) (imul_nx (-244617203/5000000000) (244617203/5000000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-39065241/39062500) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9987309579/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-474692487/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (80607/1600000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-270469033/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2442583971/10000000000) := imul_px (-270469033/1000000000) (-2442583971/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-12838061/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (17031381/1250000000) := imul_px (-12838061/1000000000) (17031381/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (660862903/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1255887151/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (99674327/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1584792547/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6r : (625324054760265229/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2512405127752826679/102400000000000000) := imul_nn (625324054760265229/25600000000000000) (2512405127752826679/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5847951/1048576) (5961841/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11533/2048) (56945/1048576) (by norm_num) hx6
  have hc6r : (7608528111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1034894467/1250000000) := cos_encl2 _ (11533/2048) (isub (7608528111/10000000000) (1034894467/1250000000) (imul_nn (793798051/1000000000) (7949703337/10000000000) pt55.1 hd6.1 (by norm_num)) (imul_nx (-329452399/10000000000) (329452399/10000000000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1624551871/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-45006503/80000000) := sin_encl2 _ (11533/2048) (iadd (-1624551871/2500000000) (-45006503/80000000) (imul_py (-47394399/78125000) (-6057537287/10000000000) pt55.2 hd6.1 (by norm_num)) (imul_px (-107931103/2500000000) (107931103/2500000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (7608528111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1034894467/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1624551871/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-45006503/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (24787799/156250000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (120675333/625000000) := imul_nn (24787799/156250000) (120675333/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-1515465349/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1173012319/10000000000) := imul_px (-1515465349/10000000000) (-1173012319/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1454072471/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (444257963/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (478021191/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (79862911/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp59 rp60 h1 h2
  have hx7r : (679122642019978271/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3410694013758261561/128000000000000000) := imul_nn (679122642019978271/25600000000000000) (3410694013758261561/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1463271/1048576) (1587225/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2979/2048) (61977/1048576) (by norm_num) hx7
  have hc7r : (570353503/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (873261797/5000000000) := cos_encl2 _ (2979/2048) (isub (570353503/10000000000) (873261797/5000000000) (imul_nn (1157425911/10000000000) (579725593/5000000000) pt58.1 hd7.1 (by norm_num)) (imul_px (-73384051/1250000000) (73384051/1250000000) pt58.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (78773409/80000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1000108659/1000000000) := sin_encl2 _ (2979/2048) (iadd (78773409/80000000) (1000108659/1000000000) (imul_nn (19830413/20000000) (1986511243/2000000000) pt58.2 hd7.1 (by norm_num)) (imul_px (-548243/80000000) (548243/80000000) pt58.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (570353503/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (873261797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (78773409/80000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1000108659/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (51958069/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (359362409/10000000000) := imul_nn (51958069/5000000000) (359362409/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (179402521/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (514452621/2500000000) := imul_nn (179402521/1000000000) (514452621/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (75301527/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4801942039/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2272046401/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4054383259/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 8 (by norm_num) rp62 rp63 h1 h2
  have hx8r : (725725098045936449/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14578964648723576997/512000000000000000) := imul_nn (725725098045936449/25600000000000000) (14578964648723576997/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (421503/131072) (438017/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (6715/2048) (8257/131072) (by norm_num) hx8
  have hc8r : (-499608799/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9800181193/10000000000) := cos_encl2 _ (6715/2048) (isub (-499608799/500000000) (-9800181193/10000000000) (imul_py (-4953003273/5000000000) (-9886350627/10000000000) pt61.1 hd8.1 (by norm_num)) (imul_nx (-43084717/5000000000) (43084717/5000000000) pt61.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1991895473/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-741105503/10000000000) := sin_encl2 _ (6715/2048) (iadd (-1991895473/10000000000) (-741105503/10000000000) (imul_py (-1367857569/10000000000) (-1365143407/10000000000) pt61.2 hd8.1 (by norm_num)) (imul_nx (-39002369/625000000) (39002369/625000000) pt61.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-499608799/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9800181193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1991895473/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-741105503/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1844589591/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1588656269/10000000000) := imul_px (-1844589591/10000000000) (-1588656269/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-367710663/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-30034187/2500000000) := imul_px (-367710663/10000000000) (-30034187/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (1167471489/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (321328577/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (952167869/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3934246511/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-301245541/5000000000) (-9120871/625000000) hM hS8 (by norm_num)
  have e2 := imul_nn (25961452053/10000000000) (10774610269/2000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1844589591/1250000000) (-1588656269/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (10602244243/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (41017867257/10000000000) := iadd (10602244243/10000000000) (41017867257/10000000000) (iadd (25358960971/10000000000) (53727117409/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3978979977/2500000000) (5500084603/1250000000) hT hS8 (by norm_num)
  have f2 := imul_py (-737671221/10000000000) (-238041967/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (-367710663/1250000000) (-30034187/312500000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (17115055859/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (47680033349/10000000000) := isub (17115055859/10000000000) (47680033349/10000000000) (isub (25846339/16000000) (8947669609/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (198582033/10000000000) (345860549/10000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-1007038851/2000000000) (-1637801759/10000000000) hT hi8 (by norm_num)
  have hY := iadd (-2418306111/5000000000) (-129194121/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-25258628169/10000000000) (-10828926521/5000000000) hT hr8 (by norm_num)
  have v2 := imul_nx (15017093/10000000000) (275783/40000000) hM hi8 (by norm_num)
  have hYI := isub (-25327573919/10000000000) (-4334574027/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-21/128) (-13/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-187672153473/1000000000) (-1859551391601/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8725/1024) (102700195313/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (295418797579/10000000000) (346178100817/10000000000) hw hr8 (by norm_num)
  have g2 := imul_px (-3776395691/10000000000) (-1023626099/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (9113825059/312500000) (172577237359/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-18943971127/10000000000) (-13536158151/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (5585011423/2500000000) (69009051981/10000000000) hw hi8 (by norm_num)
  have hZI := isub (-21988255777/2500000000) (-35876203843/10000000000) g3 g4 (by norm_num)
  have hPR2 : (7143078267/5000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (146973539/31250000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (27035313601/10000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (59970109853/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7143078267/5000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (27035313601/10000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (13/16) (7/8) (7011/512) (3097131/16777216) (7143078267/5000000000) (27035313601/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (7011/512) ≤ t) (h4 : t ≤ (3521/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7011/512) ≤ t ∧ t ≤ (3521/256) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp44 rp45 h1 h2
  have hx2r : (2429827441449623577/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1220285611377348257/128000000000000000) := imul_nn (2429827441449623577/256000000000000000) (1220285611377348257/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3364175/1048576) (3408561/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3307/1024) (22193/1048576) (by norm_num) hx2
  have hc2r : (-9979973123/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9940582213/10000000000) := cos_encl2 _ (3307/1024) (isub (-9979973123/10000000000) (-9940582213/10000000000) (imul_py (-9961393227/10000000000) (-9959162109/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2322487/1250000000) (2322487/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1088695709/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-666835421/10000000000) := sin_encl2 _ (3307/1024) (iadd (-1088695709/10000000000) (-666835421/10000000000) (imul_py (-219465969/2500000000) (-438833627/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-210831833/10000000000) (210831833/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9979973123/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9940582213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1088695709/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-666835421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-11365083/20000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1355034793/2500000000) := imul_px (-11365083/20000000) (-1355034793/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-154974329/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-90898619/2500000000) := imul_px (-154974329/2500000000) (-90898619/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (8634917/20000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1144965207/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-154974329/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-90898619/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3r : (3851185377922792479/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3868213868403545479/256000000000000000) := imul_nn (3851185377922792479/256000000000000000) (3868213868403545479/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2597659/1048576) (2667749/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2571/1024) (35045/1048576) (by norm_num) hx3
  have hc3r : (-20680981/25000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3936810473/5000000000) := cos_encl2 _ (2571/1024) (isub (-20680981/25000000) (-3936810473/5000000000) (imul_py (-4037630843/5000000000) (-403537583/500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-98565357/5000000000) (98565357/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5625135751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (308410247/500000000) := sin_encl2 _ (2571/1024) (iadd (5625135751/10000000000) (308410247/500000000) (imul_nn (5895023243/10000000000) (737289681/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-67471873/2500000000) (67471873/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-20680981/25000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3936810473/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5625135751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (308410247/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1694104687/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3010878563/10000000000) := imul_px (-1694104687/5000000000) (-3010878563/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (268882017/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1263187769/5000000000) := imul_nn (268882017/1250000000) (1263187769/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (464624563/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (313796453/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (76557941/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1081390531/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp50 rp51 h1 h2
  have hx4r : (4859654882902507269/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (244057122275313319/12800000000000000) := imul_nn (4859654882902507269/256000000000000000) (244057122275313319/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (34911/262144) (56993/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (359/2048) (11041/262144) (by norm_num) hx4
  have hc4r : (195291373/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4960103691/5000000000) := cos_encl2 _ (359/2048) (isub (195291373/200000000) (4960103691/5000000000) (imul_nn (9838021147/10000000000) (1969350977/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-73452497/10000000000) (73452497/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (663846533/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (107934629/500000000) := sin_encl2 _ (359/2048) (iadd (663846533/5000000000) (107934629/500000000) (imul_nn (1742419403/10000000000) (1743966243/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-414726337/10000000000) (414726337/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (195291373/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4960103691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (663846533/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (107934629/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2903022371/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3216230909/10000000000) := imul_nn (2903022371/10000000000) (3216230909/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (394725339/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (27994793/400000000) := imul_nn (394725339/10000000000) (27994793/400000000) hp4 hs4 (by norm_num)
  have hS4 : (3832271497/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2392606587/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1925884159/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2862650887/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp53 rp54 h1 h2
  have hx5r : (11283769204068933837/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (566683088968359979/25600000000000000) := imul_nn (11283769204068933837/512000000000000000) (566683088968359979/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3343965/1048576) (3446179/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6631/2048) (51107/1048576) (by norm_num) hx5
  have hc5r : (-5000289187/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-395805009/400000000) := cos_encl2 _ (6631/2048) (isub (-5000289187/5000000000) (-395805009/400000000) (imul_py (-2488440793/2500000000) (-9941940427/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-23407601/5000000000) (23407601/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-722830403/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-474238377/10000000000) := sin_encl2 _ (6631/2048) (iadd (-722830403/5000000000) (-474238377/10000000000) (imul_py (-960520029/10000000000) (-479689577/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-485140777/10000000000) (485140777/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-5000289187/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-395805009/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-722830403/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-474238377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1352328489/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2420038557/10000000000) := imul_px (-1352328489/5000000000) (-2420038557/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-195489523/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-57991947/5000000000) := imul_px (-195489523/5000000000) (-57991947/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1127614519/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2365174617/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1534905113/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2746666993/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6r : (12562025638751345331/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1261757018231023069/51200000000000000) := imul_nn (12562025638751345331/512000000000000000) (1261757018231023069/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1490381/262144) (1518899/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (11755/2048) (14259/262144) (by norm_num) hx6
  have hc6r : (826543087/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8840614703/10000000000) := cos_encl2 _ (11755/2048) (isub (826543087/1000000000) (8840614703/10000000000) (imul_nn (2136672921/2500000000) (8559353889/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-140630407/5000000000) (140630407/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2818201699/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4697602953/10000000000) := sin_encl2 _ (11755/2048) (iadd (-2818201699/5000000000) (-4697602953/10000000000) (imul_py (-1034165577/2000000000) (-2581589233/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-465575513/10000000000) (465575513/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (826543087/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8840614703/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2818201699/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4697602953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (215423363/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1030872381/5000000000) := imul_nn (215423363/1250000000) (1030872381/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-65724079/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-195895109/2000000000) := imul_px (-65724079/500000000) (-195895109/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2851001423/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4426919379/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (220423533/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (220898931/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp59 rp60 h1 h2
  have hx7r : (13642776055020251169/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1712887408706723571/64000000000000000) := imul_nn (13642776055020251169/512000000000000000) (1712887408706723571/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1586813/1048576) (1710467/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (805/512) (61827/1048576) (by norm_num) hx7
  have hc7r : (-604320561/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (574960149/10000000000) := cos_encl2 _ (805/512) (isub (-604320561/10000000000) (574960149/10000000000) (imul_py (-14692977/10000000000) (-2933487/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-9212931/156250000) (9212931/156250000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9981739811/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000427773/5000000000) := sin_encl2 _ (805/512) (iadd (9981739811/10000000000) (5000427773/5000000000) (imul_nn (9982606151/10000000000) (4999994603/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-43317/500000000) (43317/500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-604320561/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (574960149/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9981739811/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (5000427773/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-7771513/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (14787881/1250000000) := imul_px (-7771513/625000000) (14787881/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (1818633277/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (411552589/2000000000) := imul_nn (1818633277/10000000000) (411552589/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (545331443/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4545222427/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (203905681/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3824954393/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 8 (by norm_num) rp62 rp63 h1 h2
  have hx8r : (14578964648710774911/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7321713668257839767/256000000000000000) := imul_nn (14578964648710774911/512000000000000000) (7321713668257839767/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3504127/1048576) (3636225/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6973/2048) (66049/1048576) (by norm_num) hx8
  have hc8r : (-1963903767/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9472612577/10000000000) := cos_encl2 _ (6973/2048) (isub (-1963903767/2000000000) (-9472612577/10000000000) (imul_py (-1931128649/2000000000) (-9636488167/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-16387559/1000000000) (16387559/1000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3209845973/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-198828161/1000000000) := sin_encl2 _ (6973/2048) (iadd (-3209845973/10000000000) (-198828161/1000000000) (imul_py (-325205549/1250000000) (-2596483191/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-608201581/10000000000) (608201581/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1963903767/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9472612577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3209845973/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-198828161/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-113294781/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1535555829/10000000000) := imul_px (-113294781/625000000) (-1535555829/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-296274229/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-322309963/10000000000) := imul_px (-296274229/5000000000) (-322309963/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (913940719/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1504833299/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (22601693/156250000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (350264443/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (175905/1048576) := rpow_mid 9 (by norm_num) rp64 rp65 h1 h2
  have hx9r : (3851185377924419031/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7736427736803967831/256000000000000000) := imul_nn (3851185377924419031/128000000000000000) (7736427736803967831/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5194967/1048576) (5334825/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10283/2048) (69929/1048576) (by norm_num) hx9
  have hc9r : (2395175093/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (918176913/2500000000) := cos_encl2 _ (10283/2048) (isub (2395175093/10000000000) (918176913/2500000000) (imul_nn (1515282131/5000000000) (3037318483/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-635389169/10000000000) (635389169/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4865066403/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1162978933/1250000000) := sin_encl2 _ (10283/2048) (iadd (-4865066403/5000000000) (-1162978933/1250000000) (imul_py (-9527575581/10000000000) (-9506388689/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-8102289/400000000) (8102289/400000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2395175093/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (918176913/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4865066403/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1162978933/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2801977/80000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (616119041/10000000000) := imul_nn (2801977/80000000) (616119041/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-102018059/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1360501883/10000000000) := imul_px (-102018059/625000000) (-1360501883/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (316046961/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3625785639/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-11611287/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2142142547/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-84979351/1250000000) (-3950587/250000000) hM hS9 (by norm_num)
  have e2 := imul_px (-1277604423/5000000000) (14731413883/5000000000) hT hI9 (by norm_num)
  have e3 := icmul (25217793/80000000) (5545071369/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-82819529/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (6969975131/2000000000) := iadd (-82819529/10000000000) (6969975131/2000000000) (iadd (-1617521827/5000000000) (14652402143/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3462195693/2000000000) (24934357881/5000000000) hT hS9 (by norm_num)
  have f2 := imul_nx (-25103233/625000000) (34833861/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-918162531/625000000) (-12244516947/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (29520661551/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (32480483993/5000000000) := isub (29520661551/10000000000) (32480483993/5000000000) (isub (4319036151/2500000000) (5027036749/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-115522321/10000000000) (-4378089/1000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-22450349109/10000000000) (-9314920607/5000000000) hT hi9 (by norm_num)
  have hY := iadd (-2256587143/1000000000) (-2334202763/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (599507469/1250000000) (8474043529/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (34012547/2000000000) (306054177/10000000000) hM hi9 (by norm_num)
  have hYI := isub (179600223/400000000) (4151990397/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-21/128) (-13/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-946669998169/5000000000) (-1876096534729/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (85583496093/10000000000) (10563/1024) hT h2s (by norm_num)
  have g1 := imul_py (-29163070571/2500000000) (-65709741751/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-2104720229/1250000000) (-5821825379/5000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-33372511029/2500000000) (-77353392509/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (599507469/2000000000) (6355532647/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (127621643409/5000000000) (154523897163/5000000000) hw hi9 (by norm_num)
  have hZI := isub (-306050256981/10000000000) (-248887754171/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2004493149/2500000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (9083315251/2000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (11267436239/5000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (60411448957/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2004493149/2500000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (11267436239/5000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (13/16) (7/8) (3521/256) (175905/1048576) (2004493149/2500000000) (11267436239/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (25/32)) (h3 : (3521/256) ≤ t) (h4 : t ≤ (14115/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3521/256) ≤ t ∧ t ≤ (14115/1024) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-7/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1220285611374144147/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (978377245361617191/102400000000000000) := imul_nn (1220285611374144147/128000000000000000) (978377245361617191/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (852021/262144) (857547/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3339/1024) (2763/262144) (by norm_num) hx2
  have hc2r : (-4970814779/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-247900517/250000000) := cos_encl2 _ (3339/1024) (isub (-4970814779/5000000000) (-247900517/250000000) (imul_py (-124113761/125000000) (-4964274679/5000000000) pt66.1 hd2.1 (by norm_num)) (imul_nx (-6264339/5000000000) (6264339/5000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-25866619/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-135494913/1250000000) := sin_encl2 _ (3339/1024) (iadd (-25866619/200000000) (-135494913/1250000000) (imul_py (-1188678141/10000000000) (-1188612113/10000000000) pt66.2 hd2.1 (by norm_num)) (imul_nx (-104652809/10000000000) (104652809/10000000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4970814779/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-247900517/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-25866619/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-135494913/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1477832473/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-576975831/1000000000) := imul_px (-1477832473/2500000000) (-576975831/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-769019391/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-315357511/5000000000) := imul_px (-769019391/10000000000) (-315357511/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1022167527/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (423024169/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-769019391/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-315357511/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1934106934198566869/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3101382490912584177/204800000000000000) := imul_nn (1934106934198566869/128000000000000000) (3101382490912584177/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2667407/1048576) (2702449/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1311/512) (17521/1048576) (by norm_num) hx3
  have hc3r : (-8450608041/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826600667/1000000000) := cos_encl2 _ (1311/512) (isub (-8450608041/10000000000) (-826600667/1000000000) (imul_py (-835889081/1000000000) (-8357723901/10000000000) pt67.1 hd3.1 (by norm_num)) (imul_px (-91717231/10000000000) (91717231/10000000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5348546203/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5628655363/10000000000) := sin_encl2 _ (1311/512) (iadd (5348546203/10000000000) (5628655363/10000000000) (imul_nn (5488217649/10000000000) (5488983917/10000000000) pt67.2 hd3.1 (by norm_num)) (imul_nx (-69835723/5000000000) (69835723/5000000000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8450608041/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-826600667/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5348546203/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5628655363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3707209891/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1751921517/5000000000) := imul_px (-3707209891/10000000000) (-1751921517/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (453434581/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2469243247/10000000000) := imul_nn (453434581/2000000000) (2469243247/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (381460217/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (11349979/156250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (749076757/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (73541129/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2440571222749925559/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (195675449072198097/10240000000000000) := imul_nn (2440571222749925559/128000000000000000) (195675449072198097/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (227733/1048576) (271979/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (61/256) (22123/1048576) (by norm_num) hx4
  have hc4r : (483274481/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1953449887/2000000000) := cos_encl2 _ (61/256) (isub (483274481/500000000) (1953449887/2000000000) (imul_nn (9715288141/10000000000) (4858725457/5000000000) pt68.1 hd4.1 (by norm_num)) (imul_px (-49798521/10000000000) (49798521/10000000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2154782451/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2565348001/10000000000) := sin_encl2 _ (61/256) (iadd (2154782451/10000000000) (2565348001/10000000000) (imul_nn (2359802561/10000000000) (2360327891/10000000000) pt68.2 hd4.1 (by norm_num)) (imul_px (-20502011/1000000000) (20502011/1000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (483274481/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1953449887/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2154782451/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2565348001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3272384317/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3453245551/10000000000) := imul_nn (3272384317/10000000000) (3453245551/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (364765603/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (906987851/10000000000) := imul_nn (364765603/5000000000) (906987851/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1826922267/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4179644207/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (27846059/125000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (686379019/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5666830889677181007/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (454344322680397677/20480000000000000) := imul_nn (5666830889677181007/256000000000000000) (454344322680397677/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3446145/1048576) (3497599/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6781/2048) (25727/1048576) (by norm_num) hx5
  have hc5r : (-98981637/100000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4906224089/5000000000) := cos_encl2 _ (6781/2048) (isub (-98981637/100000000) (-4906224089/5000000000) (imul_py (-394271573/400000000) (-9853822553/10000000000) pt69.1 hd5.1 (by norm_num)) (imul_nx (-66199/16000000) (66199/16000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-241020839/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1443982963/10000000000) := sin_encl2 _ (6781/2048) (iadd (-241020839/1250000000) (-1443982963/10000000000) (imul_py (-84316431/500000000) (-337164211/2000000000) pt69.2 hd5.1 (by norm_num)) (imul_nx (-60459523/2500000000) (60459523/2500000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-98981637/100000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4906224089/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-241020839/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1443982963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-592048529/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1395329771/5000000000) := imul_px (-592048529/2000000000) (-1395329771/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-57665659/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-51333581/1250000000) := imul_px (-57665659/1000000000) (-51333581/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (693601889/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (277796933/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (165102813/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (583711857/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (6308785091148693041/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1011627396326662347/40960000000000000) := imul_nn (6308785091148693041/256000000000000000) (1011627396326662347/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6075589/1048576) (6132539/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5961/1024) (28475/1048576) (by norm_num) hx6
  have hc6r : (2206942627/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4536554863/5000000000) := cos_encl2 _ (5961/1024) (isub (2206942627/2500000000) (4536554863/5000000000) (imul_nn (1789757941/2000000000) (8952090529/10000000000) pt70.1 hd6.1 (by norm_num)) (imul_nx (-121019197/10000000000) (121019197/10000000000) pt70.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-293722893/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4211719371/10000000000) := sin_encl2 _ (5961/1024) (iadd (-293722893/625000000) (-4211719371/10000000000) (imul_py (-2228232213/5000000000) (-4454821233/10000000000) pt70.2 hd6.1 (by norm_num)) (imul_px (-121550931/5000000000) (121550931/5000000000) pt70.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2206942627/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4536554863/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-293722893/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4211719371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2177309439/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2366698611/10000000000) := imul_nn (2177309439/10000000000) (2366698611/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-30646761/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-519395941/5000000000) := imul_px (-30646761/250000000) (-519395941/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (89715979/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (938920819/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (42515769/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (648027773/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (6851549634820468459/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1373326087696415973/51200000000000000) := imul_nn (6851549634820468459/256000000000000000) (1373326087696415973/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1710355/1048576) (1772269/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3401/2048) (30957/1048576) (by norm_num) hx7
  have hc7r : (-1191311783/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-602844523/10000000000) := cos_encl2 _ (3401/2048) (isub (-1191311783/10000000000) (-602844523/10000000000) (imul_py (-89727367/1000000000) (-224220659/2500000000) pt71.1 hd7.1 (by norm_num)) (imul_px (-294038113/10000000000) (294038113/10000000000) pt71.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (99288331/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4993076883/5000000000) := sin_encl2 _ (3401/2048) (iadd (99288331/100000000) (4993076883/5000000000) (imul_nn (4977661609/5000000000) (311239489/312500000) pt71.2 hd7.1 (by norm_num)) (imul_nx (-13245059/5000000000) (13245059/5000000000) pt71.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1191311783/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-602844523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (99288331/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4993076883/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-69205753/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-131817227/10000000000) := imul_px (-69205753/2500000000) (-131817227/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2171026187/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (580116221/2500000000) := imul_nn (2171026187/10000000000) (580116221/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (648522079/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3623866049/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2596183877/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (361652043/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (7321713668251410421/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5870263472164692321/204800000000000000) := imul_nn (7321713668251410421/256000000000000000) (5870263472164692321/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1817909/524288) (1851083/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3583/1024) (16587/524288) (by norm_num) hx8
  have hc8r : (-947867661/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9252611173/10000000000) := cos_encl2 _ (3583/1024) (isub (-947867661/1000000000) (-9252611173/10000000000) (imul_py (-374719521/400000000) (-4681649879/5000000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-22137717/2000000000) (22137717/2000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-759012471/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-800139437/2500000000) := sin_encl2 _ (3583/1024) (iadd (-759012471/2000000000) (-800139437/2500000000) (imul_py (-3498685521/10000000000) (-1748467291/5000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-148188417/5000000000) (148188417/5000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-947867661/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9252611173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-759012471/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-800139437/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1992647879/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1822740933/10000000000) := imul_px (-1992647879/10000000000) (-1822740933/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-797814217/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-315250879/5000000000) := imul_px (-797814217/10000000000) (-315250879/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (601440437/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (450281279/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (89918483/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (186626167/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1934106934199383741/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6202764981822664353/204800000000000000) := imul_nn (1934106934199383741/64000000000000000) (6202764981822664353/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5334815/1048576) (5404897/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1311/256) (35041/1048576) (by norm_num) hx9
  have hc9r : (3665339049/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (428086409/1000000000) := cos_encl2 _ (1311/256) (isub (3665339049/10000000000) (428086409/1000000000) (imul_nn (1985996013/5000000000) (3974211113/10000000000) pt73.1 hd9.1 (by norm_num)) (imul_nx (-306652977/10000000000) (306652977/10000000000) pt73.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1861834489/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9038430621/10000000000) := sin_encl2 _ (1311/256) (iadd (-1861834489/2000000000) (-9038430621/10000000000) (imul_py (-9176363443/10000000000) (-9171239623/10000000000) pt73.2 hd9.1 (by norm_num)) (imul_px (-66404501/5000000000) (66404501/5000000000) pt73.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3665339049/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (428086409/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1861834489/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9038430621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (10290391/156250000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (823853259/10000000000) := imul_nn (10290391/156250000) (823853259/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-358310467/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1624017579/10000000000) := imul_px (-358310467/2000000000) (-1624017579/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1260025461/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (20999827/80000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (272693/400000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1362001093/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-328122297/5000000000) (-275630569/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (5860303/625000000) (18774067801/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (92613519/156250000) (7414679331/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (536478547/1000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (25913116563/10000000000) := iadd (536478547/1000000000) (25913116563/10000000000) (iadd (-281239873/5000000000) (1156152327/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17330272063/10000000000) (36183173597/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-170250137/5000000000) (-1491289/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-3224794203/2000000000) (-14616158211/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (31947921563/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (26323822443/5000000000) := isub (31947921563/10000000000) (26323822443/5000000000) (isub (2166470419/1250000000) (36523673871/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (25/32) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-41192663/2000000000) (-72032737/5000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-12347539653/5000000000) (-22336585529/10000000000) hT hi9 (by norm_num)
  have hY := iadd (-24901042621/10000000000) (-22480651003/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (9058116677/10000000000) (11356141359/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (71050769/2000000000) (111972021/2500000000) hM hi9 (by norm_num)
  have hYI := isub (8610228593/10000000000) (5500443757/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-25/128) (-21/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1901989221573/10000000000) (-1893339996337/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3521/512) (77536010743/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-78348000939/5000000000) (-31173134173/2500000000) hw hr9 (by norm_num)
  have g2 := imul_px (-1389098211/1000000000) (-2792073191/2500000000) hwi hi9 (by norm_num)
  have hZ := iadd (-42646745997/2500000000) (-8491301841/625000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2264529169/5000000000) (1277565903/2000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (307481743707/10000000000) (170375661553/5000000000) hw hi9 (by norm_num)
  have hZI := isub (-5253472887/156250000) (-18818369637/625000000) g3 g4 (by norm_num)
  have hPR2 : (751280093/500000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (37105667231/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (23334308687/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (22777311989/5000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (751280093/500000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (23334308687/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (3/4) (25/32) (14115/1024) (3228779/16777216) (751280093/500000000) (23334308687/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (25/32)) (h3 : (14115/1024) ≤ t) (h4 : t ≤ (7073/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14115/1024) ≤ t ∧ t ≤ (7073/512) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-7/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (978377245359048261/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2451315004053389441/256000000000000000) := imul_nn (978377245359048261/102400000000000000) (2451315004053389441/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3430113/1048576) (3452191/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6721/2048) (11039/1048576) (by norm_num) hx2
  have hc2r : (-9916662381/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4943351093/5000000000) := cos_encl2 _ (6721/2048) (isub (-9916662381/10000000000) (-4943351093/5000000000) (imul_py (-2475489161/2500000000) (-9901407923/10000000000) pt74.1 hd2.1 (by norm_num)) (imul_nx (-14705737/10000000000) (14705737/10000000000) pt74.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1501117107/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-258510361/2000000000) := sin_encl2 _ (6721/2048) (iadd (-1501117107/10000000000) (-258510361/2000000000) (imul_py (-1396873161/10000000000) (-1396795751/10000000000) pt74.2 hd2.1 (by norm_num)) (imul_nx (-52121973/5000000000) (52121973/5000000000) pt74.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9916662381/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4943351093/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1501117107/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-258510361/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1474121079/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-719087373/1250000000) := imul_px (-1474121079/2500000000) (-719087373/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-223142453/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-94010891/1250000000) := imul_px (-223142453/2500000000) (-94010891/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (1025878921/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (530912627/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-223142453/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-94010891/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1550691245453721747/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7770484717755829927/512000000000000000) := imul_nn (1550691245453721747/102400000000000000) (7770484717755829927/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1351141/524288) (1368603/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (83/32) (8731/524288) (by norm_num) hx3
  have hc3r : (-8623238487/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8448580917/10000000000) := cos_encl2 _ (83/32) (isub (-8623238487/10000000000) (-8448580917/10000000000) (imul_py (-2134125387/2500000000) (-266728683/312500000) pt75.1 hd3.1 (by norm_num)) (imul_px (-86736939/10000000000) (86736939/10000000000) pt75.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2532793567/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1070125423/2000000000) := sin_encl2 _ (83/32) (iadd (2532793567/5000000000) (1070125423/2000000000) (imul_nn (1041549203/2000000000) (2604234117/5000000000) pt75.2 hd3.1 (by norm_num)) (imul_nx (-142158881/10000000000) (142158881/10000000000) pt75.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8623238487/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8448580917/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2532793567/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1070125423/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-18914707/50000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3581233669/10000000000) := imul_px (-18914707/50000000) (-3581233669/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2147230567/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2347274619/10000000000) := imul_nn (2147230567/10000000000) (2347274619/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (80143571/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (666067347/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (250932151/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1595187491/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1956754490719409217/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (490263000810363847/25600000000000000) := imul_nn (1956754490719409217/102400000000000000) (490263000810363847/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271791/1048576) (315985/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (287/1024) (22097/1048576) (by norm_num) hx4
  have hc4r : (9549371829/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (966809111/1000000000) := cos_encl2 _ (287/1024) (isub (9549371829/10000000000) (966809111/1000000000) (imul_nn (384306583/400000000) (2402449591/2500000000) pt76.1 hd4.1 (by norm_num)) (imul_px (-29146373/5000000000) (29146373/5000000000) pt76.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1281529747/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2968694831/10000000000) := sin_encl2 _ (287/1024) (iadd (1281529747/5000000000) (2968694831/10000000000) (imul_nn (345696257/1250000000) (2766184269/10000000000) pt76.2 hd4.1 (by norm_num)) (imul_px (-101255281/5000000000) (101255281/5000000000) pt76.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9549371829/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (966809111/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1281529747/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2968694831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3233071043/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (136727511/400000000) := imul_nn (3233071043/10000000000) (136727511/400000000) hp4 hc4 (by norm_num)
  have hi4 : (27117469/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (262398137/2500000000) := imul_nn (27117469/312500000) (262398137/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3553645327/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2042127561/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2122419763/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2644780039/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (4543443226798830441/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1138355435465268427/51200000000000000) := imul_nn (4543443226798830441/204800000000000000) (1138355435465268427/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (874197/262144) (887083/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (215/64) (6443/262144) (by norm_num) hx5
  have hc5r : (-4908447351/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-606733523/625000000) := cos_encl2 _ (215/64) (isub (-4908447351/5000000000) (-606733523/625000000) (imul_py (-976379007/1000000000) (-9760841/10000000) pt77.1 hd5.1 (by norm_num)) (imul_nx (-6638079/1250000000) (6638079/1250000000) pt77.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2400624213/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60000653/312500000) := sin_encl2 _ (215/64) (iadd (-2400624213/10000000000) (-60000653/312500000) (imul_py (-1080324429/5000000000) (-2159996251/10000000000) pt77.2 hd5.1 (by norm_num)) (imul_nx (-47995071/2000000000) (47995071/2000000000) pt77.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4908447351/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-606733523/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2400624213/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-60000653/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-587187507/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2760879511/10000000000) := imul_px (-587187507/2000000000) (-2760879511/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-717954399/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-273026901/5000000000) := imul_px (-717954399/10000000000) (-273026901/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (38606737/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1323375611/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (351116341/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2098726237/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (5058136981628162583/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2534622945171265597/102400000000000000) := imul_nn (5058136981628162583/204800000000000000) (2534622945171265597/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (766555/131072) (773669/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12033/2048) (3557/131072) (by norm_num) hx6
  have hc6r : (1133672891/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9287963933/10000000000) := cos_encl2 _ (12033/2048) (isub (1133672891/1250000000) (9287963933/10000000000) (imul_nn (2294245823/2500000000) (9180363769/10000000000) pt78.1 hd6.1 (by norm_num)) (imul_nx (-26900041/2500000000) (26900041/2500000000) pt78.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-84281923/200000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3714367183/10000000000) := sin_encl2 _ (12033/2048) (iadd (-84281923/200000000) (-3714367183/10000000000) (imul_py (-1982480837/5000000000) (-3963501659/10000000000) pt78.2 hd6.1 (by norm_num)) (imul_px (-62283619/2500000000) (62283619/2500000000) pt78.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1133672891/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9287963933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-84281923/200000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3714367183/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1118450773/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2422742809/10000000000) := imul_nn (1118450773/5000000000) (2422742809/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-219847347/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-458061677/5000000000) := imul_px (-219847347/2000000000) (-458061677/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1427304669/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (187305921/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (305228629/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1182602883/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (5493304350780511917/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3440855621068632723/128000000000000000) := imul_nn (5493304350780511917/204800000000000000) (3440855621068632723/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (886063/524288) (917201/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1761/1024) (15569/524288) (by norm_num) hx7
  have hc7r : (-11109193/62500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297370199/2500000000) := cos_encl2 _ (1761/1024) (isub (-11109193/62500000) (-297370199/2500000000) (imul_py (-185475369/1250000000) (-370787181/2500000000) pt79.1 hd7.1 (by norm_num)) (imul_px (-36708491/1250000000) (36708491/1250000000) pt79.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (246022029/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1986673209/2000000000) := sin_encl2 _ (1761/1024) (iadd (246022029/250000000) (1986673209/2000000000) (imul_nn (9884943447/10000000000) (4944651879/5000000000) pt79.2 hd7.1 (by norm_num)) (imul_nx (-44062287/10000000000) (44062287/10000000000) pt79.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-11109193/62500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-297370199/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (246022029/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1986673209/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-103256941/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-130045189/5000000000) := imul_px (-103256941/2500000000) (-130045189/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1075897363/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1154099347/5000000000) := imul_nn (1075897363/5000000000) (1154099347/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1220790787/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1743014021/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (491404671/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3490801577/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (5870263472159537523/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14707890024307782071/512000000000000000) := imul_nn (5870263472159537523/204800000000000000) (14707890024307782071/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3701905/1048576) (3768175/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7295/2048) (33135/1048576) (by norm_num) hx8
  have hc8r : (-4629076511/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-44978243/50000000) := cos_encl2 _ (7295/2048) (isub (-4629076511/5000000000) (-44978243/50000000) (imul_py (-456458991/500000000) (-4562310901/5000000000) pt80.1 hd8.1 (by norm_num)) (imul_nx (-64486601/5000000000) (64486601/5000000000) pt80.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-109247817/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-947727691/2500000000) := sin_encl2 _ (7295/2048) (iadd (-109247817/250000000) (-947727691/2500000000) (imul_py (-4081430611/10000000000) (-4079392833/10000000000) pt80.2 hd8.1 (by norm_num)) (imul_nx (-288482069/10000000000) (288482069/10000000000) pt80.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4629076511/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-44978243/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-109247817/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-947727691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1946288469/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-886059979/5000000000) := imul_px (-1946288469/10000000000) (-886059979/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-918661707/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-149359961/2000000000) := imul_px (-918661707/10000000000) (-149359961/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (99058621/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (428477021/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (96147603/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (686000443/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1550691245454376683/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15540969435505386103/512000000000000000) := imul_nn (1550691245454376683/51200000000000000) (15540969435505386103/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1351141/262144) (1368603/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (83/16) (8731/262144) (by norm_num) hx9
  have hc9r : (1068915639/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2435271869/5000000000) := cos_encl2 _ (83/16) (isub (1068915639/2500000000) (2435271869/5000000000) (imul_nn (4571834561/10000000000) (4574371733/10000000000) pt81.1 hd9.1 (by norm_num)) (imul_nx (-59234401/2000000000) (59234401/2000000000) pt81.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-904477401/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8530403/9765625) := sin_encl2 _ (83/16) (iadd (-904477401/1000000000) (-8530403/9765625) (imul_py (-8892419427/10000000000) (-1777497451/2000000000) pt81.2 hd9.1 (by norm_num)) (imul_px (-152354583/10000000000) (152354583/10000000000) pt81.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1068915639/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2435271869/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-904477401/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8530403/9765625) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (192061859/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (23433431/250000000) := imul_nn (192061859/2500000000) (23433431/250000000) hp9 hc9 (by norm_num)
  have hi9 : (-1740668797/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-78476063/500000000) := imul_px (-1740668797/10000000000) (-78476063/500000000) hp9 hs9 (by norm_num)
  have hS9 : (1263540541/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (662811331/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-202307149/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (9175629/78125000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (10845/65536) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (650019771751954953/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8143092181376598237/256000000000000000) := imul_nn (650019771751954953/20480000000000000) (8143092181376598237/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (169511/524288) (206297/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (367/1024) (18393/524288) (by norm_num) hx10
  have hc10r : (9235777077/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (948765649/1000000000) := cos_encl2 _ (367/1024) (isub (9235777077/10000000000) (948765649/1000000000) (imul_nn (9358835443/10000000000) (2341149531/2500000000) pt82.1 hd10.1 (by norm_num)) (imul_px (-61529183/5000000000) (61529183/5000000000) pt82.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (198566421/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1918138201/5000000000) := sin_encl2 _ (367/1024) (iadd (198566421/625000000) (1918138201/5000000000) (imul_nn (3505590289/10000000000) (3507748849/10000000000) pt82.2 hd10.1 (by norm_num)) (imul_px (-328527553/10000000000) (328527553/10000000000) pt82.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9235777077/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (948765649/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (198566421/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1918138201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (764175433/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (421792919/2500000000) := imul_nn (764175433/5000000000) (421792919/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (525745321/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (341098821/5000000000) := imul_nn (525745321/10000000000) (341098821/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2791891407/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4338417/10000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (80859543/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (928339077/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-4338417/40000000) (-122145249/2000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (111458247/250000000) (25648993327/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (764175433/500000000) (421792919/250000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (1865723429/1000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (20954991921/5000000000) := iadd (1865723429/1000000000) (20954991921/5000000000) (iadd (337372563/1000000000) (12519133541/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19241966411/5000000000) (14983214571/2500000000) hT hS10 (by norm_num)
  have f2 := imul_py (-464169539/10000000000) (-707521/100000000) hM hI10 (by norm_num)
  have f3 := icmul (525745321/1000000000) (341098821/500000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (15866354251/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (55139574613/10000000000) := isub (15866354251/5000000000) (55139574613/10000000000) (isub (19277342461/5000000000) (60397027823/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (25/32) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-421792919/10000000000) (-334326751/10000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (3623483987/5000000000) (2356046837/2500000000) hT hi10 (by norm_num)
  have hY := iadd (1365035011/2000000000) (9089860597/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (10533531481/5000000000) (1456709627/625000000) hT hr10 (by norm_num)
  have v2 := imul_py (-170549411/10000000000) (-28751697/2500000000) hM hi10 (by norm_num)
  have hYI := isub (84728279/40000000) (23477903443/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-25/128) (-21/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1910344276429/10000000000) (-475419180393/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (68920898437/10000000000) (77706298829/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-16115393773/500000000) (-145321463213/5000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (3623483987/10000000000) (5301105383/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-318684391473/10000000000) (-285341821043/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (10533531481/10000000000) (3277596661/2500000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-130323236079/10000000000) (-49989881921/5000000000) hw hi10 (by norm_num)
  have hZI := isub (110513295323/10000000000) (143433622723/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1432075091/1250000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (36119547807/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (20914700907/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (5717977491/1250000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1432075091/1250000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (20914700907/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (3/4) (25/32) (7073/512) (745865/4194304) (1432075091/1250000000) (20914700907/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

end RB2_G4x_c62
end EM

#print axioms EM.RB2_G4x_c62.tile0
#print axioms EM.RB2_G4x_c62.tile1
#print axioms EM.RB2_G4x_c62.tile2
#print axioms EM.RB2_G4x_c62.tile3
#print axioms EM.RB2_G4x_c62.tile4
#print axioms EM.RB2_G4x_c62.tile5
