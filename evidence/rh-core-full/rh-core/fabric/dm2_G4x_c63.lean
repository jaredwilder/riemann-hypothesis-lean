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
namespace RB2_G4x_c63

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

theorem pt0 : ((-4957879623/5000000000) ≤ Real.cos (1675/512) ∧ Real.cos (1675/512) ≤ (-1983151849/2000000000)) ∧ ((-129526777/1000000000) ≤ Real.sin (1675/512) ∧ Real.sin (1675/512) ≤ (-1295267769/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (13/16) 26 32 (9552849/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (4881017/8388608) :=
  rpow_hi 2 (by norm_num) (25/32) 25 32 (4881017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1689772091/2000000000) ≤ Real.cos (2639/1024) ∧ Real.cos (2639/1024) ≤ (-4224430227/5000000000)) ∧ ((1069892649/2000000000) ≤ Real.sin (2639/1024) ∧ Real.sin (2639/1024) ≤ (2674731623/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (13/16) 26 32 (6871613/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (7111629/16777216) :=
  rpow_hi 3 (by norm_num) (25/32) 25 32 (7111629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4832877533/5000000000) ≤ Real.cos (531/2048) ∧ Real.cos (531/2048) ≤ (9665755067/10000000000)) ∧ ((256382117/1000000000) ≤ Real.sin (531/2048) ∧ Real.sin (531/2048) ≤ (2563821171/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (13/16) 26 32 (5439337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (2840081/8388608) :=
  rpow_hi 4 (by norm_num) (25/32) 25 32 (2840081/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2453171469/2500000000) ≤ Real.cos (6831/2048) ∧ Real.cos (6831/2048) ≤ (-78501487/80000000)) ∧ ((-385289289/2000000000) ≤ Real.sin (6831/2048) ∧ Real.sin (6831/2048) ≤ (-481611611/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (13/16) 26 32 (2268697/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1192861/4194304) :=
  rpow_hi 5 (by norm_num) (25/32) 25 32 (1192861/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9068528581/10000000000) ≤ Real.cos (11977/2048) ∧ Real.cos (11977/2048) ≤ (4534264291/5000000000)) ∧ ((-842894759/2000000000) ≤ Real.sin (11977/2048) ∧ Real.sin (11977/2048) ≤ (-2107236897/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (13/16) 26 32 (3912657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (4137991/16777216) :=
  rpow_hi 6 (by norm_num) (25/32) 25 32 (4137991/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-148579239/1250000000) ≤ Real.cos (3461/2048) ∧ Real.cos (3461/2048) ≤ (-1188633911/10000000000)) ∧ ((4964553087/5000000000) ≤ Real.sin (3461/2048) ∧ Real.sin (3461/2048) ≤ (397164247/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (13/16) 26 32 (3452053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1834245/8388608) :=
  rpow_hi 7 (by norm_num) (25/32) 25 32 (1834245/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-2313061631/2500000000) ≤ Real.cos (7231/2048) ∧ Real.cos (7231/2048) ≤ (-9252246523/10000000000)) ∧ ((-474274681/1250000000) ≤ Real.sin (7231/2048) ∧ Real.sin (7231/2048) ≤ (-3794197447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (13/16) 26 32 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1652537/8388608) :=
  rpow_hi 8 (by norm_num) (25/32) 25 32 (1652537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1069162149/2500000000) ≤ Real.cos (2639/512) ∧ Real.cos (2639/512) ≤ (4276648597/10000000000)) ∧ ((-1807874739/2000000000) ≤ Real.sin (2639/512) ∧ Real.sin (2639/512) ≤ (-4519686847/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (13/16) 26 32 (2814475/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (3014521/16777216) :=
  rpow_hi 9 (by norm_num) (25/32) 25 32 (3014521/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((948210547/1000000000) ≤ Real.cos (331/1024) ∧ Real.cos (331/1024) ≤ (9482105471/10000000000)) ∧ ((3176425011/10000000000) ≤ Real.sin (331/1024) ∧ Real.sin (331/1024) ≤ (794106253/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2583565/16777216) ≤ (((10:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (13/16) 26 32 (2583565/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (2776325/16777216) :=
  rpow_hi 10 (by norm_num) (25/32) 25 32 (2776325/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-987044743/1000000000) ≤ Real.cos (1691/512) ∧ Real.cos (1691/512) ≤ (-9870447429/10000000000)) ∧ ((-1604452411/10000000000) ≤ Real.sin (1691/512) ∧ Real.sin (1691/512) ≤ (-160445241/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (25/32) 25 32 (9762029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 24 32 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1740940421/2000000000) ≤ Real.cos (1345/512) ∧ Real.cos (1345/512) ≤ (-1088087763/1250000000)) ∧ ((4922211013/10000000000) ≤ Real.sin (1345/512) ∧ Real.sin (1345/512) ≤ (2461105507/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (25/32) 25 32 (888953/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 24 32 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((379408117/400000000) ≤ Real.cos (165/512) ∧ Real.cos (165/512) ≤ (4742601463/5000000000)) ∧ ((3167163629/10000000000) ≤ Real.sin (165/512) ∧ Real.sin (165/512) ≤ (316716363/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (25/32) 25 32 (5680157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 24 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-4823347261/5000000000) ≤ Real.cos (1745/512) ∧ Real.cos (1745/512) ≤ (-9646694521/10000000000)) ∧ ((-1317315909/5000000000) ≤ Real.sin (1745/512) ∧ Real.sin (1745/512) ≤ (-2634631817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (25/32) 25 32 (4771439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 24 32 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((1172709473/1250000000) ≤ Real.cos (759/128) ∧ Real.cos (759/128) ≤ (1876335157/2000000000)) ∧ ((-1730907239/5000000000) ≤ Real.sin (759/128) ∧ Real.sin (759/128) ≤ (-3461814477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (25/32) 25 32 (2068993/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 24 32 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-16096691/78125000) ≤ Real.cos (1821/1024) ∧ Real.cos (1821/1024) ≤ (-2060376447/10000000000)) ∧ ((9785440659/10000000000) ≤ Real.sin (1821/1024) ∧ Real.sin (1821/1024) ≤ (489272033/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (25/32) 25 32 (3668485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 24 32 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-8854163353/10000000000) ≤ Real.cos (29/8) ∧ Real.cos (29/8) ≤ (-1106770419/1250000000)) ∧ ((-4647987881/10000000000) ≤ Real.sin (29/8) ∧ Real.sin (29/8) ≤ (-116199697/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (25/32) 25 32 (3305069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 24 32 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((2577183873/5000000000) ≤ Real.cos (1345/256) ∧ Real.cos (1345/256) ≤ (5154367747/10000000000)) ∧ ((-1713855223/2000000000) ≤ Real.sin (1345/256) ∧ Real.sin (1345/256) ≤ (-4284638057/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (25/32) 25 32 (753629/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((9:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 9 (by norm_num) (3/4) 24 32 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((1137384861/1250000000) ≤ Real.cos (219/512) ∧ Real.cos (219/512) ≤ (9099078889/10000000000)) ∧ ((4148103587/10000000000) ≤ Real.sin (219/512) ∧ Real.sin (219/512) ≤ (1037025897/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (10845/65536) ≤ (((10:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (25/32) 25 32 (10845/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((10:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (745865/4194304) :=
  rpow_hi 10 (by norm_num) (3/4) 24 32 (745865/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-348802021/2000000000) ≤ Real.cos (447/256) ∧ Real.cos (447/256) ≤ (-218001263/1250000000)) ∧ ((1969349423/2000000000) ≤ Real.sin (447/256) ∧ Real.sin (447/256) ≤ (2461686779/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2577101/16777216) ≤ (((11:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (25/32) 25 32 (2577101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((11:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (2777639/16777216) :=
  rpow_hi 11 (by norm_num) (3/4) 24 32 (2777639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1229323391/1250000000) ≤ Real.cos (6807/2048) ∧ Real.cos (6807/2048) ≤ (-9834587127/10000000000)) ∧ ((-1811324387/10000000000) ≤ Real.sin (6807/2048) ∧ Real.sin (6807/2048) ≤ (-905662193/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-8863307067/10000000000) ≤ Real.cos (681/256) ∧ Real.cos (681/256) ≤ (-4431653533/5000000000)) ∧ ((2315263907/5000000000) ≤ Real.sin (681/256) ∧ Real.sin (681/256) ≤ (926105563/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((9343884271/10000000000) ≤ Real.cos (373/1024) ∧ Real.cos (373/1024) ≤ (583992767/625000000)) ∧ ((890639753/2500000000) ≤ Real.sin (373/1024) ∧ Real.sin (373/1024) ≤ (3562559013/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-9506604031/10000000000) ≤ Real.cos (885/256) ∧ Real.cos (885/256) ≤ (-950660403/1000000000)) ∧ ((-3102334573/10000000000) ≤ Real.sin (885/256) ∧ Real.sin (885/256) ≤ (-775583643/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((9555435353/10000000000) ≤ Real.cos (12255/2048) ∧ Real.cos (12255/2048) ≤ (4777717677/5000000000)) ∧ ((-5897001/20000000) ≤ Real.sin (12255/2048) ∧ Real.sin (12255/2048) ≤ (-2948500499/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((-2634588847/10000000000) ≤ Real.cos (3763/2048) ∧ Real.cos (3763/2048) ≤ (-1317294423/5000000000)) ∧ ((9646706257/10000000000) ≤ Real.sin (3763/2048) ∧ Real.sin (3763/2048) ≤ (4823353129/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-2136007349/2500000000) ≤ Real.cos (7553/2048) ∧ Real.cos (7553/2048) ≤ (-1708805879/2000000000)) ∧ ((-2598055123/5000000000) ≤ Real.sin (7553/2048) ∧ Real.sin (7553/2048) ≤ (-1039222049/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((89244413/156250000) ≤ Real.cos (681/128) ∧ Real.cos (681/128) ≤ (5711642433/10000000000)) ∧ ((-410417899/500000000) ≤ Real.sin (681/128) ∧ Real.sin (681/128) ≤ (-8208357979/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((4393752089/5000000000) ≤ Real.cos (1019/2048) ∧ Real.cos (1019/2048) ≤ (8787504179/10000000000)) ∧ ((4772815763/10000000000) ≤ Real.sin (1019/2048) ∧ Real.sin (1019/2048) ≤ (1193203941/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((-2450420341/10000000000) ≤ Real.cos (931/512) ∧ Real.cos (931/512) ≤ (-122521017/500000000)) ∧ ((1939024911/2000000000) ≤ Real.sin (931/512) ∧ Real.sin (931/512) ≤ (2423781139/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-993142441/1000000000) ≤ Real.cos (3097/1024) ∧ Real.cos (3097/1024) ≤ (-9931424409/10000000000)) ∧ ((1169106153/10000000000) ≤ Real.sin (3097/1024) ∧ Real.sin (3097/1024) ≤ (584553077/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp68 : (2407737/16777216) ≤ (((12:ℕ)):ℝ)^(-((25/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (25/32) 25 32 (2407737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((12:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1301081/8388608) :=
  rpow_hi 12 (by norm_num) (3/4) 24 32 (1301081/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt70 : ((-492632147/500000000) ≤ Real.cos (3393/1024) ∧ Real.cos (3393/1024) ≤ (-9852642939/10000000000)) ∧ ((-1710387997/10000000000) ≤ Real.sin (3393/1024) ∧ Real.sin (3393/1024) ≤ (-427596999/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-8785215213/10000000000) ≤ Real.cos (2707/1024) ∧ Real.cos (2707/1024) ≤ (-2196303803/2500000000)) ∧ ((4777027701/10000000000) ≤ Real.sin (2707/1024) ∧ Real.sin (2707/1024) ≤ (2388513851/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((4708309557/5000000000) ≤ Real.cos (703/2048) ∧ Real.cos (703/2048) ≤ (1883323823/2000000000)) ∧ ((3365603133/10000000000) ≤ Real.sin (703/2048) ∧ Real.sin (703/2048) ≤ (1682801567/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((-9579504049/10000000000) ≤ Real.cos (3515/1024) ∧ Real.cos (3515/1024) ≤ (-598719003/625000000)) ∧ ((-2869338283/10000000000) ≤ Real.sin (3515/1024) ∧ Real.sin (3515/1024) ≤ (-1434669141/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((2368203987/2500000000) ≤ Real.cos (1525/256) ∧ Real.cos (1525/256) ≤ (9472815949/10000000000)) ∧ ((-1602011081/5000000000) ≤ Real.sin (1525/256) ∧ Real.sin (1525/256) ≤ (-3204022161/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-2346134117/10000000000) ≤ Real.cos (1851/1024) ∧ Real.cos (1851/1024) ≤ (-586533529/2500000000)) ∧ ((9720887547/10000000000) ≤ Real.sin (1851/1024) ∧ Real.sin (1851/1024) ≤ (2430221887/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-1087776233/1250000000) ≤ Real.cos (7489/2048) ∧ Real.cos (7489/2048) ≤ (-8702209863/10000000000)) ∧ ((-2463307913/5000000000) ≤ Real.sin (7489/2048) ∧ Real.sin (7489/2048) ≤ (-197064633/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((5436001267/10000000000) ≤ Real.cos (2707/512) ∧ Real.cos (2707/512) ≤ (1359000317/2500000000)) ∧ ((-1049180411/1250000000) ≤ Real.sin (2707/512) ∧ Real.sin (2707/512) ≤ (-8393443287/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((4473827341/5000000000) ≤ Real.cos (237/512) ∧ Real.cos (237/512) ≤ (8947654683/10000000000)) ∧ ((4465364003/10000000000) ≤ Real.sin (237/512) ∧ Real.sin (237/512) ≤ (1116341001/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-2098585009/10000000000) ≤ Real.cos (1825/1024) ∧ Real.cos (1825/1024) ≤ (-131161563/625000000)) ∧ ((9777317677/10000000000) ≤ Real.sin (1825/1024) ∧ Real.sin (1825/1024) ≤ (4888658839/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp80 : (1195523/8388608) ≤ (((11:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (13/16) 26 32 (1195523/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((11:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1288553/8388608) :=
  rpow_hi 11 (by norm_num) (25/32) 25 32 (1288553/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt82 : ((-988046049/1000000000) ≤ Real.cos (6117/2048) ∧ Real.cos (6117/2048) ≤ (-9880460489/10000000000)) ∧ ((385397563/2500000000) ≤ Real.sin (6117/2048) ∧ Real.sin (6117/2048) ≤ (1541590253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp83 : (2227843/16777216) ≤ (((12:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (13/16) 26 32 (2227843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((12:ℕ)):ℝ)^(-((25/32):ℝ)) ≤ (1203871/8388608) :=
  rpow_hi 12 (by norm_num) (25/32) 25 32 (1203871/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 14 16 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((2:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4776427/8388608) :=
  rpow_hi 2 (by norm_num) (13/16) 13 16 (4776427/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 14 16 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((3:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3435809/8388608) :=
  rpow_hi 3 (by norm_num) (13/16) 13 16 (3435809/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 14 16 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((4:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (2719671/8388608) :=
  rpow_hi 4 (by norm_num) (13/16) 13 16 (2719671/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 14 16 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((5:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4537399/16777216) :=
  rpow_hi 5 (by norm_num) (13/16) 13 16 (4537399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 14 16 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((6:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1956331/8388608) :=
  rpow_hi 6 (by norm_num) (13/16) 13 16 (1956331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 14 16 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((7:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1726029/8388608) :=
  rpow_hi 7 (by norm_num) (13/16) 13 16 (1726029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (7/8) 14 16 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((8:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 8 (by norm_num) (13/16) 13 16 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (7/8) 14 16 (2453337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((9:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (175905/1048576) :=
  rpow_hi 9 (by norm_num) (13/16) 13 16 (175905/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (2237275/16777216) ≤ (((10:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (7/8) 14 16 (2237275/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((10:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1291785/8388608) :=
  rpow_hi 10 (by norm_num) (13/16) 13 16 (1291785/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt103 : ((-41476187/625000000) ≤ Real.cos (3353/2048) ∧ Real.cos (3353/2048) ≤ (-663618991/10000000000)) ∧ ((1995591239/2000000000) ≤ Real.sin (3353/2048) ∧ Real.sin (3353/2048) ≤ (2494489049/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp104 : (2058263/16777216) ≤ (((11:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (7/8) 14 16 (2058263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((11:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (2391051/16777216) :=
  rpow_hi 11 (by norm_num) (13/16) 13 16 (2391051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (9348151/16777216) ≤ (((2:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (27/32) 27 32 (9348151/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((2:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4776427/8388608) :=
  rpow_hi 2 (by norm_num) (13/16) 26 32 (4776427/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (6639703/16777216) ≤ (((3:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (27/32) 27 32 (6639703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((3:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3435809/8388608) :=
  rpow_hi 3 (by norm_num) (13/16) 26 32 (3435809/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (5208727/16777216) ≤ (((4:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (27/32) 27 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((4:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (2719671/8388608) :=
  rpow_hi 4 (by norm_num) (13/16) 26 32 (2719671/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (2157415/8388608) ≤ (((5:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (27/32) 27 32 (2157415/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((5:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4537399/16777216) :=
  rpow_hi 5 (by norm_num) (13/16) 26 32 (4537399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (1849799/8388608) ≤ (((6:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (27/32) 27 32 (1849799/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((6:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1956331/8388608) :=
  rpow_hi 6 (by norm_num) (13/16) 26 32 (1956331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (3248389/16777216) ≤ (((7:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (27/32) 27 32 (3248389/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((7:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1726029/8388608) :=
  rpow_hi 7 (by norm_num) (13/16) 26 32 (1726029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (2902267/16777216) ≤ (((8:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (27/32) 27 32 (2902267/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((8:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 8 (by norm_num) (13/16) 26 32 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (1313855/8388608) ≤ (((9:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (27/32) 27 32 (1313855/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((9:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (175905/1048576) :=
  rpow_hi 9 (by norm_num) (13/16) 26 32 (175905/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (1202097/8388608) ≤ (((10:ℕ)):ℝ)^(-((27/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (27/32) 27 32 (1202097/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((10:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1291785/8388608) :=
  rpow_hi 10 (by norm_num) (13/16) 26 32 (1291785/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (25/32) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (3521/256) ≤ t) (h4 : t ≤ (7073/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3521/256) ≤ t ∧ t ≤ (7073/512) := ⟨h3, h4⟩
  have hM : (-7/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4881017/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1220285611374144147/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2451315004053389441/256000000000000000) := imul_nn (1220285611374144147/128000000000000000) (2451315004053389441/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3408181/1048576) (3452619/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1675/512) (22219/1048576) (by norm_num) hx2
  have hc2r : (-9943205569/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9886086819/10000000000) := cos_encl2 _ (1675/512) (isub (-9943205569/10000000000) (-9886086819/10000000000) (imul_py (-4957879623/5000000000) (-4956766571/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-27446323/10000000000) (27446323/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1505379631/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-542432559/5000000000) := sin_encl2 _ (1675/512) (iadd (-1505379631/10000000000) (-542432559/5000000000) (imul_py (-129526777/1000000000) (-1294976979/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-210111861/10000000000) (210111861/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9943205569/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9886086819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1505379631/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-542432559/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-45199837/78125000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5629080211/10000000000) := imul_px (-45199837/78125000) (-5629080211/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-43796203/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-308857937/5000000000) := imul_px (-43796203/500000000) (-308857937/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (32925163/78125000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4370919789/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-43796203/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-308857937/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7111629/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1934106934198566869/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7770484717755829927/512000000000000000) := imul_nn (1934106934198566869/128000000000000000) (7770484717755829927/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2667407/1048576) (2737265/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2639/1024) (34929/1048576) (by norm_num) hx3
  have hc3r : (-4313527919/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4132988789/5000000000) := cos_encl2 _ (2639/1024) (isub (-4313527919/5000000000) (-4132988789/5000000000) (imul_py (-1689772091/2000000000) (-8444172961/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-178195383/10000000000) (178195383/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2532528129/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5630902309/10000000000) := sin_encl2 _ (2639/1024) (iadd (2532528129/5000000000) (5630902309/10000000000) (imul_nn (5346495321/10000000000) (2674731623/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-281439063/10000000000) (281439063/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4313527919/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4132988789/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2532528129/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5630902309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3656889229/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-135423181/400000000) := imul_px (-3656889229/10000000000) (-135423181/400000000) hp3 hc3 (by norm_num)
  have hi3 : (414909201/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1193430667/5000000000) := imul_nn (414909201/2000000000) (1193430667/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (111506327/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (123167533/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (239724389/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (88457273/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2840081/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2440571222749925559/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (490263000810363847/25600000000000000) := imul_nn (2440571222749925559/128000000000000000) (490263000810363847/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (227759/1048576) (315985/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (531/2048) (44113/1048576) (by norm_num) hx4
  have hc4r : (9549343149/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1221701697/1250000000) := cos_encl2 _ (531/2048) (isub (9549343149/10000000000) (1221701697/1250000000) (imul_nn (4828600829/5000000000) (9665755067/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-107858509/10000000000) (107858509/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (107745977/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2970454027/10000000000) := sin_encl2 _ (531/2048) (iadd (107745977/500000000) (2970454027/10000000000) (imul_nn (640388099/2500000000) (2563821171/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-50829107/1250000000) (50829107/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9549343149/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1221701697/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (107745977/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2970454027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (386998769/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3308994081/10000000000) := imul_nn (386998769/1250000000) (3308994081/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (174661481/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1005688911/10000000000) := imul_nn (174661481/2500000000) (1005688911/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3653521787/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (858866869/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1897267869/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2774834371/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1192861/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5666830889677181007/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1138355435465268427/51200000000000000) := imul_nn (5666830889677181007/256000000000000000) (1138355435465268427/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3446145/1048576) (3548799/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6831/2048) (51327/1048576) (by norm_num) hx5
  have hc5r : (-9906983969/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1941326409/2000000000) := cos_encl2 _ (6831/2048) (isub (-9906983969/10000000000) (-1941326409/2000000000) (imul_py (-2453171469/2500000000) (-4900465069/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-94298093/10000000000) (94298093/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1203384989/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-288763/2000000) := sin_encl2 _ (6831/2048) (iadd (-1203384989/5000000000) (-288763/2000000) (imul_py (-385289289/2000000000) (-1924138533/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-480323533/10000000000) (480323533/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9906983969/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1941326409/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1203384989/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-288763/2000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2817548467/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2625156283/10000000000) := imul_px (-2817548467/10000000000) (-2625156283/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-684485923/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-48809927/1250000000) := imul_px (-684485923/10000000000) (-48809927/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (20899333/250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (834589031/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (606390973/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (476870991/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (4137991/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (6308785091148693041/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2534622945171265597/102400000000000000) := imul_nn (6308785091148693041/256000000000000000) (2534622945171265597/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (759387/131072) (773669/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (11977/2048) (7141/131072) (by norm_num) hx6
  have hc6r : (441272947/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9298139463/10000000000) := cos_encl2 _ (11977/2048) (isub (441272947/500000000) (9298139463/10000000000) (imul_nn (9055069821/10000000000) (4534264291/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-229610881/10000000000) (229610881/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4708540893/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1857075961/5000000000) := sin_encl2 _ (11977/2048) (iadd (-4708540893/10000000000) (-1857075961/5000000000) (imul_py (-842894759/2000000000) (-210410951/500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-247033549/5000000000) (247033549/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (441272947/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9298139463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4708540893/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1857075961/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2058207613/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2293325509/10000000000) := imul_nn (2058207613/10000000000) (2293325509/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1161330929/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-54136673/625000000) := imul_px (-1161330929/10000000000) (-54136673/625000000) hp6 hs6 (by norm_num)
  have hS6 : (2894180933/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3962503571/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (51451017/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1518168187/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1834245/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (6851549634820468459/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3440855621068632723/128000000000000000) := imul_nn (6851549634820468459/256000000000000000) (3440855621068632723/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (855079/524288) (916953/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3461/2048) (30937/524288) (by norm_num) hx7
  have hc7r : (-1774527081/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150167847/2500000000) := cos_encl2 _ (3461/2048) (isub (-1774527081/10000000000) (-150167847/2500000000) (imul_py (-148579239/1250000000) (-1186564557/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-585893169/10000000000) (585893169/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4920840799/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999244663/10000000000) := sin_encl2 _ (3461/2048) (iadd (4920840799/5000000000) (9999244663/10000000000) (imul_nn (4955910043/5000000000) (397164247/400000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-8767311/1250000000) (8767311/1250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1774527081/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-150167847/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4920840799/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9999244663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-194008197/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-123593179/10000000000) := imul_px (-194008197/5000000000) (-123593179/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (506252147/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (273303159/1250000000) := imul_nn (506252147/2500000000) (273303159/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (2506164539/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (479863799/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (415291921/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3704593459/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (7321713668251410421/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14707890024307782071/512000000000000000) := imul_nn (7321713668251410421/256000000000000000) (14707890024307782071/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3636147/1048576) (3768397/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7231/2048) (66125/1048576) (by norm_num) hx8
  have hc8r : (-9491515119/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4497290427/5000000000) := cos_encl2 _ (7231/2048) (isub (-9491515119/10000000000) (-4497290427/5000000000) (imul_py (-2313061631/2500000000) (-9233849449/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-47853719/2000000000) (47853719/2000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2188829987/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3203190577/10000000000) := sin_encl2 _ (7231/2048) (iadd (-2188829987/5000000000) (-3203190577/10000000000) (imul_py (-474274681/1250000000) (-3786653103/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-291731263/5000000000) (291731263/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9491515119/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4497290427/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2188829987/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3203190577/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-934903617/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-207553433/1250000000) := imul_px (-934903617/5000000000) (-207553433/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-862389217/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-295659447/5000000000) := imul_px (-862389217/10000000000) (-295659447/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (127271461/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (136155183/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (303517597/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (622654913/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3014521/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1934106934199383741/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15540969435505386103/512000000000000000) := imul_nn (1934106934199383741/64000000000000000) (15540969435505386103/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5334815/1048576) (5474529/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2639/512) (69857/1048576) (by norm_num) hx9
  have hc9r : (458118431/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2439429573/5000000000) := cos_encl2 _ (2639/512) (isub (458118431/1250000000) (2439429573/5000000000) (imul_nn (4267157997/10000000000) (4276648597/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-602210549/10000000000) (602210549/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9324287561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1746879989/2000000000) := sin_encl2 _ (2639/512) (iadd (-9324287561/10000000000) (-1746879989/2000000000) (imul_py (-1807874739/2000000000) (-9019313811/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-142456933/5000000000) (142456933/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (458118431/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2439429573/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9324287561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1746879989/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (614816127/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (175326149/2000000000) := imul_nn (614816127/10000000000) (175326149/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1675382893/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-732623049/5000000000) := imul_px (-1675382893/10000000000) (-732623049/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (156396679/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3055113673/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-92262501/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1648028467/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2583565/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2776325/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (810740211242874031/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8143092181376598237/256000000000000000) := imul_nn (810740211242874031/25600000000000000) (8143092181376598237/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (132881/524288) (206063/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (331/1024) (36591/524288) (by norm_num) hx10
  have hc10r : (4618661951/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9703793871/10000000000) := cos_encl2 _ (331/1024) (isub (4618661951/5000000000) (9703793871/10000000000) (imul_nn (4729506151/5000000000) (9482105471/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-554221/25000000) (554221/25000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (626728961/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3838198163/10000000000) := sin_encl2 _ (331/1024) (iadd (626728961/2500000000) (3838198163/10000000000) (imul_nn (633737799/2000000000) (794106253/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-661773151/10000000000) (661773151/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4618661951/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9703793871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (626728961/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3838198163/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1422478361/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (200725239/1250000000) := imul_nn (1422478361/10000000000) (200725239/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (386046173/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (9924253/156250000) := imul_nn (386046173/10000000000) (9924253/156250000) hp10 hs10 (by norm_num)
  have hS10 : (2673651793/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (932183117/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-18816583/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2283180659/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-203915057/2000000000) (-501309711/10000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-64985201/625000000) (3154089219/1000000000) hT hI10 (by norm_num)
  have e3 := icmul (1422478361/1000000000) (200725239/125000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (12165445109/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (47097601599/10000000000) := iadd (12165445109/10000000000) (47097601599/10000000000) (iadd (-2059338501/10000000000) (31039582479/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18386578053/5000000000) (64387999869/10000000000) hT hS10 (by norm_num)
  have f2 := imul_nx (-49944577/1000000000) (16464511/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (386046173/1000000000) (9924253/15625000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (1216206787/400000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (61026983909/10000000000) := isub (1216206787/400000000) (61026983909/10000000000) (isub (7351338319/2000000000) (64887445639/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (25/32) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (9/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-351269169/10000000000) (-66678673/2500000000) hM hr10 (by norm_num)
  have u2 := imul_nn (5309642871/10000000000) (1096785023/1250000000) hT hi10 (by norm_num)
  have hY := iadd (2479186851/5000000000) (2126891373/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (19564634019/10000000000) (11091637621/5000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-69469771/5000000000) (-72383657/10000000000) hM hi10 (by norm_num)
  have hYI := isub (4909254419/2500000000) (174392303/78125000) v1 v2 (by norm_num)
  have hm := imul_py (-91/512) (-75/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1910168495179/10000000000) (-1893164215087/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2417678833/312500000) (168633461/19531250) hT h2s (by norm_num)
  have g1 := imul_py (-306735222181/10000000000) (-134649256489/5000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (597334823/2000000000) (1096785023/2000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-151874274033/5000000000) (-263814587863/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2751276659/2500000000) (6932273513/5000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-121324770681/10000000000) (-73084880009/10000000000) hw hi10 (by norm_num)
  have hZI := isub (16817997329/2000000000) (135189317707/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2690212231/5000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (848399197/200000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (19944812171/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (52335052719/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2690212231/5000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (19944812171/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (25/32) (13/16) (7073/512) (2776325/16777216) (2690212231/5000000000) (19944812171/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (25/32)) (h3 : (7073/512) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7073/512) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-7/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2r : (2451315004046953011/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (2451315004046953011/256000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1726071/524288) (1737097/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1691/512) (5513/524288) (by norm_num) hx2
  have hc2r : (-9887318589/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9853030583/10000000000) := cos_encl2 _ (1691/512) (isub (-9887318589/10000000000) (-9853030583/10000000000) (imul_py (-987044743/1000000000) (-4934950871/5000000000) pt27.1 hd2.1 (by norm_num)) (imul_nx (-16871159/10000000000) (16871159/10000000000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1708242269/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-30011477/200000000) := sin_encl2 _ (1691/512) (iadd (-1708242269/10000000000) (-30011477/200000000) (imul_py (-1604452411/10000000000) (-401090927/2500000000) pt27.2 hd2.1 (by norm_num)) (imul_nx (-51894929/5000000000) (51894929/5000000000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9887318589/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9853030583/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1708242269/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-30011477/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1469759097/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5733106749/10000000000) := imul_px (-1469759097/2500000000) (-5733106749/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-253931801/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-873127307/10000000000) := imul_px (-253931801/2500000000) (-873127307/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1030240903/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4266893251/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-253931801/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-873127307/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp31 rp32 h1 h2
  have hx3r : (3885242358871474997/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (3885242358871474997/256000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (684271/262144) (693009/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (1345/512) (4369/262144) (by norm_num) hx3
  have hc3r : (-1098342213/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1724291511/2000000000) := cos_encl2 _ (1345/512) (isub (-1098342213/1250000000) (-1724291511/2000000000) (imul_py (-1740940421/2000000000) (-4351746577/5000000000) pt30.1 hd3.1 (by norm_num)) (imul_px (-82035599/10000000000) (82035599/10000000000) pt30.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2388225619/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5067287169/10000000000) := sin_encl2 _ (1345/512) (iadd (2388225619/5000000000) (5067287169/10000000000) (imul_nn (4921527393/10000000000) (2461105507/5000000000) pt30.2 hd3.1 (by norm_num)) (imul_nx (-29015231/2000000000) (29015231/2000000000) pt30.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1098342213/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1724291511/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2388225619/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5067287169/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-963666779/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-29236109/80000000) := imul_px (-963666779/2500000000) (-29236109/80000000) hp3 hc3 (by norm_num)
  have hi3 : (50616749/250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1111487897/5000000000) := imul_nn (50616749/250000000) (1111487897/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (16643531/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (306189813/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (252235689/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1349848487/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp34 rp35 h1 h2
  have hx4r : (4902630008097194967/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (4902630008097194967/256000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (39481/131072) (44999/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (165/512) (2759/131072) (by norm_num) hx4
  have hc4r : (2354108589/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1193983767/1250000000) := cos_encl2 _ (165/512) (isub (2354108589/2500000000) (1193983767/1250000000) (imul_nn (4741550783/5000000000) (4742601463/5000000000) pt33.1 hd4.1 (by norm_num)) (imul_px (-6666721/1000000000) (6666721/1000000000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1483401599/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (673364481/2000000000) := sin_encl2 _ (165/512) (iadd (1483401599/5000000000) (673364481/2000000000) (imul_nn (3166461973/10000000000) (316716363/1000000000) pt33.2 hd4.1 (by norm_num)) (imul_px (-7986351/400000000) (7986351/400000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2354108589/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1193983767/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1483401599/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (673364481/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (637612647/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3377097439/10000000000) := imul_nn (637612647/2000000000) (3377097439/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1004451987/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1190351959/10000000000) := imul_nn (1004451987/10000000000) (1190351959/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3454359731/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (797895413/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2013394743/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1270100223/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp37 rp38 h1 h2
  have hx5r : (11383554354639790191/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (11383554354639790191/512000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1774049/524288) (1799711/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1745/512) (12831/524288) (by norm_num) hx5
  have hc5r : (-606948273/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9579327793/10000000000) := cos_encl2 _ (1745/512) (isub (-606948273/625000000) (-9579327793/10000000000) (imul_py (-4823347261/5000000000) (-9643805639/10000000000) pt36.1 hd5.1 (by norm_num)) (imul_nx (-32238923/5000000000) (32238923/5000000000) pt36.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2870717209/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-599439359/2500000000) := sin_encl2 _ (1745/512) (iadd (-2870717209/10000000000) (-599439359/2500000000) (imul_py (-1317315909/5000000000) (-2633842827/10000000000) pt36.2 hd5.1 (by norm_num)) (imul_nx (-236085391/10000000000) (236085391/10000000000) pt36.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-606948273/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9579327793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2870717209/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-599439359/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2904319169/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2724360121/10000000000) := imul_px (-2904319169/10000000000) (-2724360121/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-26829533/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-340961019/5000000000) := imul_px (-26829533/312500000) (-340961019/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (275020281/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (79069809/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1154849687/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (232284801/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp40 rp41 h1 h2
  have hx6r : (12673114725843426833/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (12673114725843426833/512000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6189227/1048576) (6246229/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (759/128) (28501/1048576) (by norm_num) hx6
  have hc6r : (9284115801/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2368942557/2500000000) := cos_encl2 _ (759/128) (isub (9284115801/10000000000) (2368942557/2500000000) (imul_nn (2344552561/2500000000) (1876335157/2000000000) pt39.1 hd6.1 (by norm_num)) (imul_nx (-94094443/10000000000) (94094443/10000000000) pt39.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-464601841/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3205535451/10000000000) := sin_encl2 _ (759/128) (iadd (-464601841/1250000000) (-3205535451/10000000000) (imul_py (-1730907239/5000000000) (-3460535701/10000000000) pt39.2 hd6.1 (by norm_num)) (imul_px (-1020001/40000000) (1020001/40000000) pt39.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9284115801/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2368942557/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-464601841/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3205535451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (286232987/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (308966453/1250000000) := imul_nn (286232987/1250000000) (308966453/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-193904417/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-31624939/400000000) := imul_px (-193904417/2000000000) (-31624939/400000000) hp6 hs6 (by norm_num)
  have hS6 : (1419952229/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (467106071/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (92663801/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1067654933/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7r : (13763422484261622667/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (13763422484261622667/512000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1833731/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1821/1024) (30973/1048576) (by norm_num) hx7
  have hc7r : (-587355077/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354086749/2000000000) := cos_encl2 _ (1821/1024) (isub (-587355077/2500000000) (-354086749/2000000000) (imul_py (-16096691/78125000) (-411895521/2000000000) pt42.1 hd7.1 (by norm_num)) (imul_px (-14452193/500000000) (14452193/500000000) pt42.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2430078007/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9846300379/10000000000) := sin_encl2 _ (1821/1024) (iadd (2430078007/2500000000) (9846300379/10000000000) (imul_nn (9781171747/10000000000) (489272033/500000000) pt42.2 hd7.1 (by norm_num)) (imul_nx (-60859719/10000000000) (60859719/10000000000) pt42.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-587355077/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-354086749/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2430078007/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9846300379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-545930641/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-387120821/10000000000) := imul_px (-545930641/10000000000) (-387120821/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2125431231/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (11439837/50000000) := imul_nn (2125431231/10000000000) (11439837/50000000) hp7 hs7 (by norm_num)
  have hS7 : (2293973817/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3349727747/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2310758833/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3355622333/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp46 rp47 h1 h2
  have hx8r : (14707890024294866773/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (14707890024294866773/512000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3767991/1048576) (3834185/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (29/8) (33097/1048576) (by norm_num) hx8
  have hc8r : (-4500435661/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-870304481/1000000000) := cos_encl2 _ (29/8) (isub (-4500435661/5000000000) (-870304481/1000000000) (imul_py (-8854163353/10000000000) (-8849752779/10000000000) pt45.1 hd8.1 (by norm_num)) (imul_nx (-146707969/10000000000) (146707969/10000000000) pt45.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2463729279/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6985923/16000000) := sin_encl2 _ (29/8) (iadd (-2463729279/5000000000) (-6985923/16000000) (imul_py (-4647987881/10000000000) (-580709069/1250000000) pt45.2 hd8.1 (by norm_num)) (imul_nx (-279470677/10000000000) (279470677/10000000000) pt45.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4500435661/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-870304481/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2463729279/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6985923/16000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1892201611/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-857238877/5000000000) := imul_px (-1892201611/10000000000) (-857238877/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1035871383/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-172026139/2000000000) := imul_px (-1035871383/10000000000) (-172026139/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (200886103/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1635249993/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (25497749/200000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1247745819/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp49 rp50 h1 h2
  have hx9r : (3885242358873115933/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (3885242358873115933/128000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5474169/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1345/256) (34951/1048576) (by norm_num) hx9
  have hc9r : (1216468613/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2719998877/5000000000) := cos_encl2 _ (1345/256) (isub (1216468613/2500000000) (2719998877/5000000000) (imul_nn (5151504459/10000000000) (5154367747/10000000000) pt48.1 hd9.1 (by norm_num)) (imul_nx (-285630007/10000000000) (285630007/10000000000) pt48.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2185270209/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8392711101/10000000000) := sin_encl2 _ (1345/256) (iadd (-2185270209/2500000000) (-8392711101/10000000000) (imul_py (-1713855223/2000000000) (-4282257911/5000000000) pt48.2 hd9.1 (by norm_num)) (imul_px (-171804721/10000000000) (171804721/10000000000) pt48.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1216468613/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2719998877/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2185270209/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8392711101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (874296211/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (523464397/5000000000) := imul_nn (874296211/10000000000) (523464397/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1682222977/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1507995241/10000000000) := imul_px (-1682222977/10000000000) (-1507995241/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1276068417/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2682178787/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-407335527/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (987496397/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (10845/65536) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp52 rp53 h1 h2
  have hx10r : (1628618436274026703/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (1628618436274026703/51200000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (102951/262144) (121305/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (219/512) (9177/262144) (by norm_num) hx10
  have hc10r : (8948288679/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (924429353/1000000000) := cos_encl2 _ (219/512) (isub (8948288679/10000000000) (924429353/1000000000) (imul_nn (227337583/250000000) (9099078889/10000000000) pt51.1 hd10.1 (by norm_num)) (imul_px (-145214641/10000000000) (145214641/10000000000) pt51.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3827025993/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2233319691/5000000000) := sin_encl2 _ (219/512) (iadd (3827025993/10000000000) (2233319691/5000000000) (imul_nn (4145561787/10000000000) (1037025897/2500000000) pt51.2 hd10.1 (by norm_num)) (imul_px (-159267897/5000000000) (159267897/5000000000) pt51.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8948288679/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (924429353/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3827025993/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2233319691/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (296155367/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (164389491/1000000000) := imul_nn (296155367/2000000000) (164389491/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (633302259/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (794293877/10000000000) := imul_nn (633302259/10000000000) (794293877/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (689211313/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4326073697/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (56491683/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (890895137/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2577101/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2777639/16777216) := rpow_mid 11 (by norm_num) rp55 rp56 h1 h2
  have hx11r : (8480156632248125341/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33994961282475151551/1024000000000000000) := imul_nn (8480156632248125341/256000000000000000) (33994961282475151551/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1792731/1048576) (1869093/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (447/256) (38181/1048576) (by norm_num) hx11
  have hc11r : (-262819027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-346077961/2500000000) := cos_encl2 _ (447/256) (isub (-262819027/1250000000) (-346077961/2500000000) (imul_py (-348802021/2000000000) (-348570791/2000000000) pt54.1 hd11.1 (by norm_num)) (imul_px (-358542111/10000000000) (358542111/10000000000) pt54.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9776716141/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9910250429/10000000000) := sin_encl2 _ (447/256) (iadd (9776716141/10000000000) (9910250429/10000000000) (imul_nn (4920109727/5000000000) (2461686779/2500000000) pt54.2 hd11.1 (by norm_num)) (imul_nx (-63503313/10000000000) (63503313/10000000000) pt54.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-262819027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-346077961/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9776716141/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9910250429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-43512367/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-212640251/10000000000) := imul_px (-43512367/1250000000) (-212640251/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (150177389/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (205092863/1250000000) := imul_nn (150177389/1000000000) (205092863/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (602186579/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2056716723/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (863870311/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1711266589/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-514179181/5000000000) (-65864157/1250000000) hM hS11 (by norm_num)
  have e2 := imul_nn (11933895917/5000000000) (47384036001/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-478636037/1250000000) (-2339042761/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (2376293147/1250000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (2782379999/625000000) := iadd (2376293147/1250000000) (2782379999/625000000) (iadd (89216537/39062500) (9371424549/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2079719567/625000000) (56949361293/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-171126659/2000000000) (-377943261/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (1651951279/1000000000) (2256021493/1250000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (15605284389/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (20642740899/5000000000) := isub (15605284389/10000000000) (20642740899/5000000000) (isub (33653456333/10000000000) (14451248647/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (25/32) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (23257527/5000000000) (43512367/5000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (20746185007/10000000000) (11357818433/5000000000) hT hi11 (by norm_num)
  have hY := iadd (20792700061/10000000000) (28503327/12500000) u1 u2 (by norm_num)
  have v1 := imul_px (-2409667293/5000000000) (-2937508779/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-205092863/5000000000) (-164256519/5000000000) hM hi11 (by norm_num)
  have hYI := isub (-1122705387/2500000000) (-2527323053/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-25/128) (-21/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-239839707613/1250000000) (-477507944107/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (7073/1024) (15575317383/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (8122992727/2000000000) (534322861/80000000) hw hr11 (by norm_num)
  have g2 := imul_nn (10373092503/10000000000) (12777545737/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (25494028069/5000000000) (39783951681/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-542175141/2000000000) (-1468754389/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-314812238691/10000000000) (-28684358509/1000000000) hw hi11 (by norm_num)
  have hZI := isub (56826541877/2000000000) (156671742151/5000000000) g3 g4 (by norm_num)
  have hPR2 : (999410941/1250000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (34724517101/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (475536661/250000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (1434522089/312500000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (999410941/1250000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (475536661/250000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (3/4) (25/32) (14177/1024) (2777639/16777216) (999410941/1250000000) (475536661/250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (25/32)) (h3 : (14177/1024) ≤ t) (h4 : t ≤ (111/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14177/1024) ≤ t ∧ t ≤ (111/8) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-7/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9762029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2r : (4913373789392570739/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (38469668521126287/4000000000000000) := imul_nn (4913373789392570739/512000000000000000) (38469668521126287/4000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3474171/1048576) (3496197/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6807/2048) (11013/1048576) (by norm_num) hx2
  have hc2r : (-4926805567/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4907510349/5000000000) := cos_encl2 _ (6807/2048) (isub (-4926805567/5000000000) (-4907510349/5000000000) (imul_py (-1229323391/1250000000) (-307313897/312500000) pt57.1 hd2.1 (by norm_num)) (imul_nx (-9512003/5000000000) (9512003/5000000000) pt57.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1914615239/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1707933631/10000000000) := sin_encl2 _ (6807/2048) (iadd (-1914615239/10000000000) (-1707933631/10000000000) (imul_py (-1811324387/10000000000) (-1811224483/10000000000) pt57.2 hd2.1 (by norm_num)) (imul_nx (-25822713/2500000000) (25822713/2500000000) pt57.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4926805567/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4907510349/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1914615239/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1707933631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-585899381/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5710990231/10000000000) := imul_px (-585899381/1000000000) (-5710990231/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1138437339/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-49689107/500000000) := imul_px (-1138437339/10000000000) (-49689107/500000000) hp2 hs2 (by norm_num)
  have hS2 : (414100619/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4289009769/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1138437339/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-49689107/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (888953/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp31 rp32 h1 h2
  have hx3r : (7787513208217291253/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (121945964042258889/8000000000000000) := imul_nn (7787513208217291253/512000000000000000) (121945964042258889/8000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1385921/524288) (1403455/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (681/256) (8767/524288) (by norm_num) hx3
  have hc3r : (-4470368741/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8784637489/10000000000) := cos_encl2 _ (681/256) (isub (-4470368741/5000000000) (-8784637489/10000000000) (imul_py (-8863307067/10000000000) (-138469811/156250000) pt58.1 hd3.1 (by norm_num)) (imul_px (-15486083/2000000000) (15486083/2000000000) pt58.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (56020883/125000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778737603/10000000000) := sin_encl2 _ (681/256) (iadd (56020883/125000000) (4778737603/10000000000) (imul_nn (1157470107/2500000000) (926105563/2000000000) pt58.2 hd3.1 (by norm_num)) (imul_nx (-37052447/2500000000) (37052447/2500000000) pt58.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4470368741/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8784637489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (56020883/125000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4778737603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3922225509/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-744736657/2000000000) := imul_px (-3922225509/10000000000) (-744736657/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (474929161/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2096391553/10000000000) := imul_nn (474929161/2500000000) (2096391553/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (218780681/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (141331621/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (152255861/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1102609413/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5680157/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp34 rp35 h1 h2
  have hx4r : (9826747578791733783/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7693933704220329/400000000000000) := imul_nn (9826747578791733783/512000000000000000) (7693933704220329/400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (179953/524288) (201999/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (373/1024) (11023/524288) (by norm_num) hx4
  have hc4r : (1853383469/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9418786021/10000000000) := cos_encl2 _ (373/1024) (isub (1853383469/2000000000) (9418786021/10000000000) (imul_nn (4670909547/5000000000) (583992767/625000000) pt59.1 hd4.1 (by norm_num)) (imul_px (-74901749/10000000000) (74901749/10000000000) pt59.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3365319217/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1879505707/5000000000) := sin_encl2 _ (373/1024) (iadd (3365319217/10000000000) (1879505707/5000000000) (imul_nn (1780885809/5000000000) (3562559013/10000000000) pt59.2 hd4.1 (by norm_num)) (imul_px (-196452401/10000000000) (196452401/10000000000) pt59.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1853383469/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9418786021/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3365319217/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1879505707/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (784360549/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (83251127/250000000) := imul_nn (784360549/2500000000) (83251127/250000000) hp4 hc4 (by norm_num)
  have hi4 : (1139375061/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1329011769/10000000000) := imul_nn (1139375061/10000000000) (1329011769/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3356222877/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (973842891/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (950327183/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1215810591/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4771439/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp37 rp38 h1 h2
  have hx5r : (22817001284565008559/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (17864760828028389/800000000000000) := imul_nn (22817001284565008559/1024000000000000000) (17864760828028389/800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (224963/65536) (228157/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (885/256) (1597/65536) (by norm_num) hx5
  have hc5r : (-598887663/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714091439/5000000000) := cos_encl2 _ (885/256) (isub (-598887663/625000000) (-4714091439/5000000000) (imul_py (-9506604031/10000000000) (-1900756291/2000000000) pt60.1 hd5.1 (by norm_num)) (imul_nx (-75598577/10000000000) (75598577/10000000000) pt60.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3333994221/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-143487691/500000000) := sin_encl2 _ (885/256) (iadd (-3333994221/10000000000) (-143487691/500000000) (imul_py (-3102334573/10000000000) (-775353367/2500000000) pt60.2 hd5.1 (by norm_num)) (imul_nx (-1809841/78125000) (1809841/78125000) pt60.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-598887663/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4714091439/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3333994221/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-143487691/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1432874099/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2681374519/10000000000) := imul_px (-1432874099/5000000000) (-2681374519/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-997097257/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-32646311/400000000) := imul_px (-997097257/10000000000) (-32646311/400000000) hp5 hs5 (by norm_num)
  have hS5 : (490474679/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (242799409/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (903557109/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1615463407/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2068993/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp40 rp41 h1 h2
  have hx6r : (25401773995232894417/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (39777060216882579/1600000000000000) := imul_nn (25401773995232894417/1024000000000000000) (39777060216882579/1600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6246013/1048576) (6303107/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12255/2048) (28547/1048576) (by norm_num) hx6
  have hc6r : (9471622653/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4817853463/5000000000) := cos_encl2 _ (12255/2048) (isub (9471622653/10000000000) (4817853463/5000000000) (imul_nn (382075769/400000000) (4777717677/5000000000) pt61.1 hd6.1 (by norm_num)) (imul_nx (-20067893/2500000000) (20067893/2500000000) pt61.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3208642839/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2687265481/10000000000) := sin_encl2 _ (12255/2048) (iadd (-3208642839/10000000000) (-2687265481/10000000000) (imul_py (-5897001/20000000) (-147370391/500000000) pt61.2 hd6.1 (by norm_num)) (imul_px (-260142339/10000000000) (260142339/10000000000) pt61.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9471622653/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4817853463/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3208642839/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2687265481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (146006949/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2513450723/10000000000) := imul_nn (146006949/625000000) (2513450723/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-836966683/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-331397859/5000000000) := imul_px (-836966683/10000000000) (-331397859/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2826585863/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (465930971/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (33295213/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (952667689/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3668485/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7r : (27587168183143931083/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (53999006636309661/2000000000000000) := imul_nn (27587168183143931083/1024000000000000000) (53999006636309661/2000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (473917/262144) (489411/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3763/2048) (7747/262144) (by norm_num) hx7
  have hc7r : (-1459836373/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-234835449/1000000000) := cos_encl2 _ (3763/2048) (isub (-1459836373/5000000000) (-234835449/1000000000) (imul_py (-2634588847/10000000000) (-2633438389/10000000000) pt62.1 hd7.1 (by norm_num)) (imul_px (-285083899/10000000000) (285083899/10000000000) pt62.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (956463521/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9724564839/10000000000) := sin_encl2 _ (3763/2048) (iadd (956463521/1000000000) (9724564839/10000000000) (imul_nn (9642493791/10000000000) (4823353129/5000000000) pt62.2 hd7.1 (by norm_num)) (imul_nx (-77858581/10000000000) (77858581/10000000000) pt62.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1459836373/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-234835449/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (956463521/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9724564839/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-678439191/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-256744123/5000000000) := imul_px (-678439191/10000000000) (-256744123/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1045695567/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (282459991/1250000000) := imul_nn (1045695567/5000000000) (282459991/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (134259167/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1606979761/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (53949539/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3212347617/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3305069/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp46 rp47 h1 h2
  have hx8r : (29480242736381779477/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (230818011126560697/8000000000000000) := imul_nn (29480242736381779477/1024000000000000000) (230818011126560697/8000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3834077/1048576) (3900195/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7553/2048) (33059/1048576) (by norm_num) hx8
  have hc8r : (-4353924931/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2093990653/2500000000) := cos_encl2 _ (7553/2048) (isub (-4353924931/5000000000) (-2093990653/2500000000) (imul_py (-2136007349/2500000000) (-4269891539/5000000000) pt63.1 hd8.1 (by norm_num)) (imul_nx (-81910233/5000000000) (81910233/5000000000) pt63.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2732741149/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2462077883/5000000000) := sin_encl2 _ (7553/2048) (iadd (-2732741149/5000000000) (-2462077883/5000000000) (imul_py (-2598055123/5000000000) (-2596763909/5000000000) pt63.2 hd8.1 (by norm_num)) (imul_nx (-67343013/2500000000) (67343013/2500000000) pt63.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4353924931/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2093990653/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2732741149/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2462077883/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-457650347/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-165004339/1000000000) := imul_px (-457650347/2500000000) (-165004339/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1148977031/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-242511549/2500000000) := imul_px (-1148977031/10000000000) (-242511549/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (79386321/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (390979033/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1009004529/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2242301421/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (753629/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp49 rp50 h1 h2
  have hx9r : (7787513208220580317/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (243891928084419321/8000000000000000) := imul_nn (7787513208220580317/256000000000000000) (243891928084419321/8000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1385921/262144) (1403455/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (681/128) (8767/262144) (by norm_num) hx9
  have hc9r : (5433932479/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5986158251/10000000000) := cos_encl2 _ (681/128) (isub (5433932479/10000000000) (5986158251/10000000000) (imul_nn (5708448297/10000000000) (5711642433/10000000000) pt64.1 hd9.1 (by norm_num)) (imul_nx (-137257909/5000000000) (137257909/5000000000) pt64.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4199687507/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4006375283/5000000000) := sin_encl2 _ (681/128) (iadd (-4199687507/5000000000) (-4006375283/5000000000) (imul_py (-410417899/500000000) (-20509419/25000000) pt64.2 hd9.1 (by norm_num)) (imul_px (-95508517/5000000000) (95508517/5000000000) pt64.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5433932479/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5986158251/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4199687507/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4006375283/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (488182199/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (230407501/2000000000) := imul_nn (488182199/5000000000) (230407501/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-323292323/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1439724253/10000000000) := imul_px (-323292323/2000000000) (-1439724253/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (646954841/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2715953637/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-303728543/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (50161073/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (10845/65536) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp52 rp53 h1 h2
  have hx10r : (3264374886336332047/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (127793472661219059/4000000000000000) := imul_nn (3264374886336332047/102400000000000000) (127793472661219059/4000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (485143/1048576) (558313/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1019/2048) (36585/1048576) (by norm_num) hx10
  have hc10r : (8615631179/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2238507139/2500000000) := cos_encl2 _ (1019/2048) (isub (8615631179/10000000000) (2238507139/2500000000) (imul_nn (2195538889/2500000000) (8787504179/10000000000) pt65.1 hd10.1 (by norm_num)) (imul_px (-166524377/10000000000) (166524377/10000000000) pt65.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1115828293/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2539706661/5000000000) := sin_encl2 _ (1019/2048) (iadd (1115828293/2500000000) (2539706661/5000000000) (imul_nn (476991073/1000000000) (1193203941/2500000000) pt65.2 hd10.1 (by norm_num)) (imul_px (-153298779/5000000000) (153298779/5000000000) pt65.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8615631179/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2238507139/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1115828293/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2539706661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1425728151/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1592277649/10000000000) := imul_nn (1425728151/10000000000) (1592277649/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (738596059/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (451631143/5000000000) := imul_nn (738596059/10000000000) (451631143/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2719637833/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2154115643/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (131138973/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (852919727/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2577101/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2777639/16777216) := rpow_mid 11 (by norm_num) rp55 rp56 h1 h2
  have hx11r : (16997480641224610909/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (266166375280718193/8000000000000000) := imul_nn (16997480641224610909/512000000000000000) (266166375280718193/8000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (467099/262144) (486245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (931/512) (9573/262144) (by norm_num) hx11
  have hc11r : (-4381981/15625000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-418947787/2000000000) := cos_encl2 _ (931/512) (isub (-4381981/15625000) (-418947787/2000000000) (imul_py (-2450420341/10000000000) (-1224393217/5000000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-354047499/10000000000) (354047499/10000000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (74993557/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2446152311/2500000000) := sin_encl2 _ (931/512) (iadd (74993557/78125000) (2446152311/2500000000) (imul_nn (605541249/625000000) (2423781139/2500000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-5592793/625000000) (5592793/625000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4381981/15625000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-418947787/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (74993557/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2446152311/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-464308217/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-4022087/125000000) := imul_px (-464308217/10000000000) (-4022087/125000000) hp11 hc11 (by norm_num)
  have hi11 : (73725117/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (809970863/5000000000) := imul_nn (73725117/500000000) (809970863/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (140958101/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1993232163/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1605641313/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (166289059/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2407737/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1301081/8388608) := rpow_mid 12 (by norm_num) rp68 rp69 h1 h2
  have hx12r : (35228521574031192151/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (275824638126567123/8000000000000000) := imul_nn (35228521574031192151/1024000000000000000) (275824638126567123/8000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (782937/262144) (802727/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3097/1024) (9895/262144) (by norm_num) hx12
  have hc12r : (-9975553993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4940109857/5000000000) := cos_encl2 _ (3097/1024) (isub (-9975553993/10000000000) (-4940109857/5000000000) (imul_py (-993142441/1000000000) (-9924349297/10000000000) pt67.1 hd12.1 (by norm_num)) (imul_px (-44129583/10000000000) (44129583/10000000000) pt67.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (396698737/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (308796393/2000000000) := sin_encl2 _ (3097/1024) (iadd (396698737/5000000000) (308796393/2000000000) (imul_nn (233654657/2000000000) (584553077/5000000000) pt67.2 hd12.1 (by norm_num)) (imul_nx (-374875811/10000000000) (374875811/10000000000) pt67.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9975553993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4940109857/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (396698737/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (308796393/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-773608909/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-70896657/500000000) := imul_px (-773608909/5000000000) (-70896657/500000000) hp12 hc12 (by norm_num)
  have hi12 : (113862303/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (239473057/10000000000) := imul_nn (113862303/10000000000) (239473057/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (354055899/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1284265593/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (6716811/39062500) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3565254237/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-642132797/10000000000) (-30979891/2000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (11903028693/5000000000) (49467902539/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-2320826727/1250000000) (-212689971/125000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (4597310773/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (8074451351/2500000000) := iadd (4597310773/10000000000) (8074451351/2500000000) (iadd (23163924589/10000000000) (12328250771/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4901807109/5000000000) (17819185103/5000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-22282839/250000000) (-47017677/1250000000) hM hI12 (by norm_num)
  have f3 := icmul (341586909/2500000000) (718419171/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (146121579/200000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (3516333613/1000000000) := isub (146121579/200000000) (3516333613/1000000000) (isub (5089877817/5000000000) (18264841883/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (25/32) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (155086437/5000000000) (77360891/2000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (31527849/200000000) (1661344333/5000000000) hT hi12 (by norm_num)
  have hY := iadd (471641331/2500000000) (3709493121/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-858705889/400000000) (-19630896607/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-11973653/2000000000) (-12453689/5000000000) hM hi12 (by norm_num)
  have hYI := isub (-21442739847/10000000000) (-9785514171/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-25/128) (-21/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-24667/128) (-1918405160903/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (17305908203/2500000000) (999/128) hT h2s (by norm_num)
  have g1 := imul_nx (272017025359/10000000000) (2329420283/78125000) hw hr12 (by norm_num)
  have g2 := imul_nn (31527849/400000000) (14952099/80000000) hwi hi12 (by norm_num)
  have hZ := iadd (17050326349/625000000) (300034808599/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3018887891/2500000000) (-9815448303/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-46149077321/10000000000) (-2184340297/1000000000) hw hi12 (by norm_num)
  have hZI := isub (4883925703/5000000000) (18166814509/5000000000) g3 g4 (by norm_num)
  have hPR2 : (4637044917/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (16719048901/5000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8579712711/5000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (46137022923/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4637044917/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8579712711/5000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (3/4) (25/32) (111/8) (1301081/8388608) (4637044917/10000000000) (8579712711/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (25/32) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (7073/512) ≤ t) (h4 : t ≤ (111/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7073/512) ≤ t ∧ t ≤ (111/8) := ⟨h3, h4⟩
  have hM : (-7/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4881017/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2451315004046953011/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (38469668521126287/4000000000000000) := imul_nn (2451315004046953011/256000000000000000) (38469668521126287/4000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (863047/262144) (874169/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3393/1024) (5561/262144) (by norm_num) hx2
  have hc2r : (-988892631/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1962828531/2000000000) := cos_encl2 _ (3393/1024) (isub (-988892631/1000000000) (-1962828531/2000000000) (imul_py (-492632147/500000000) (-394017041/400000000) pt70.1 hd2.1 (by norm_num)) (imul_nx (-3628337/1000000000) (3628337/1000000000) pt70.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1919397349/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-750496897/5000000000) := sin_encl2 _ (3393/1024) (iadd (-1919397349/10000000000) (-750496897/5000000000) (imul_py (-1710387997/10000000000) (-855001573/5000000000) pt70.2 hd2.1 (by norm_num)) (imul_nx (-26126169/1250000000) (26126169/1250000000) pt70.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-988892631/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1962828531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1919397349/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-750496897/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2876998033/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5588115623/10000000000) := imul_px (-2876998033/5000000000) (-5588115623/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1116825473/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-854657117/10000000000) := imul_px (-1116825473/10000000000) (-854657117/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2123001967/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4411884377/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1116825473/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-854657117/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7111629/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3885242358871474997/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (121945964042258889/8000000000000000) := imul_nn (3885242358871474997/256000000000000000) (121945964042258889/8000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1368513/524288) (1403455/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2707/1024) (17471/524288) (by norm_num) hx3
  have hc3r : (-8944401483/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1077643901/1250000000) := cos_encl2 _ (2707/1024) (isub (-8944401483/10000000000) (-1077643901/1250000000) (imul_py (-8785215213/10000000000) (-4390168739/5000000000) pt71.1 hd3.1 (by norm_num)) (imul_px (-15918627/1000000000) (15918627/1000000000) pt71.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4481623139/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5069779959/10000000000) := sin_encl2 _ (2707/1024) (iadd (4481623139/10000000000) (5069779959/10000000000) (imul_nn (1193593849/2500000000) (2388513851/5000000000) pt71.2 hd3.1 (by norm_num)) (imul_nx (-292752257/10000000000) (292752257/10000000000) pt71.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8944401483/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1077643901/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4481623139/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5069779959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-947851911/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3531051559/10000000000) := imul_px (-947851911/2500000000) (-3531051559/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1835583437/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1074504679/5000000000) := imul_nn (1835583437/10000000000) (1074504679/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (45459629/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (440416409/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (179689491/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1294352241/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2840081/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4902630008097194967/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7693933704220329/400000000000000) := imul_nn (4902630008097194967/256000000000000000) (7693933704220329/400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (157937/524288) (201999/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (703/2048) (22031/524288) (by norm_num) hx4
  have hc4r : (9266880099/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2389511111/2500000000) := cos_encl2 _ (703/2048) (isub (9266880099/10000000000) (2389511111/2500000000) (imul_nn (2352076357/2500000000) (1883323823/2000000000) pt72.1 hd4.1 (by norm_num)) (imul_px (-141425329/10000000000) (141425329/10000000000) pt72.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1483468941/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1880648491/5000000000) := sin_encl2 _ (703/2048) (iadd (1483468941/5000000000) (1880648491/5000000000) (imul_nn (336263173/1000000000) (1682801567/5000000000) pt72.2 hd4.1 (by norm_num)) (imul_px (-49461731/1250000000) (49461731/1250000000) pt72.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9266880099/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2389511111/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1483468941/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1880648491/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3004412877/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (25888081/80000000) := imul_nn (3004412877/10000000000) (25888081/80000000) hp4 hc4 (by norm_num)
  have hi4 : (240477547/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (159179987/1250000000) := imul_nn (240477547/2500000000) (159179987/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (3459009167/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4116842943/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (210083519/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2567792137/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1192861/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11383554354639790191/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (17864760828028389/800000000000000) := imul_nn (11383554354639790191/512000000000000000) (17864760828028389/800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (221763/65536) (228157/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (3515/1024) (3197/65536) (by norm_num) hx5
  have hc5r : (-971947711/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-942813273/1000000000) := cos_encl2 _ (3515/1024) (isub (-971947711/1000000000) (-942813273/1000000000) (imul_py (-9579504049/10000000000) (-9568105791/10000000000) pt73.1 hd5.1 (by norm_num)) (imul_nx (-139973061/10000000000) (139973061/10000000000) pt73.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-333664899/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2398613467/10000000000) := sin_encl2 _ (3515/1024) (iadd (-333664899/1000000000) (-2398613467/10000000000) (imul_py (-2869338283/10000000000) (-1432962087/5000000000) pt73.2 hd5.1 (by norm_num)) (imul_nx (-467310707/10000000000) (467310707/10000000000) pt73.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-971947711/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-942813273/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-333664899/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2398613467/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1382110737/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2549836211/10000000000) := imul_px (-1382110737/5000000000) (-2549836211/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-948943723/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-64870443/1000000000) := imul_px (-948943723/10000000000) (-64870443/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (694787693/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (391751683/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (731724429/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1919087707/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (4137991/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12673114725843426833/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (39777060216882579/1600000000000000) := imul_nn (12673114725843426833/512000000000000000) (39777060216882579/1600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (193417/32768) (196983/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (1525/256) (1783/32768) (by norm_num) hx6
  have hc6r : (9284452641/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9647155901/10000000000) := cos_encl2 _ (1525/256) (isub (9284452641/10000000000) (9647155901/10000000000) (imul_nn (9458792593/10000000000) (9472815949/10000000000) pt74.1 hd6.1 (by norm_num)) (imul_nx (-10896247/625000000) (10896247/625000000) pt74.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1859732499/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1341918079/5000000000) := sin_encl2 _ (1525/256) (iadd (-1859732499/5000000000) (-1341918079/5000000000) (imul_py (-1602011081/5000000000) (-1599639497/5000000000) pt74.2 hd6.1 (by norm_num)) (imul_px (-128860709/2500000000) (128860709/2500000000) pt74.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9284452641/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9647155901/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1859732499/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1341918079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (433050139/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2379408139/10000000000) := imul_nn (433050139/2000000000) (2379408139/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-183476361/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-312952111/5000000000) := imul_px (-183476361/2000000000) (-312952111/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (715009597/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3946414871/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5801793/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (258636697/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1834245/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13763422484261622667/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (53999006636309661/2000000000000000) := imul_nn (13763422484261622667/512000000000000000) (53999006636309661/2000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (229175/131072) (244681/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (1851/1024) (7753/131072) (by norm_num) hx7
  have hc7r : (-146056569/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-44175813/250000000) := cos_encl2 _ (1851/1024) (isub (-146056569/500000000) (-44175813/250000000) (imul_py (-2346134117/10000000000) (-2342029783/10000000000) pt75.1 hd7.1 (by norm_num)) (imul_px (-574997263/10000000000) (574997263/10000000000) pt75.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (298909573/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4929831507/5000000000) := sin_encl2 _ (1851/1024) (iadd (298909573/312500000) (4929831507/5000000000) (imul_nn (4851940901/5000000000) (2430221887/2500000000) pt75.2 hd7.1 (by norm_num)) (imul_nx (-69387733/5000000000) (69387733/5000000000) pt75.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-146056569/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-44175813/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (298909573/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4929831507/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-638731793/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-363581771/10000000000) := imul_px (-638731793/10000000000) (-363581771/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (984050453/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2155904483/10000000000) := imul_nn (984050453/5000000000) (2155904483/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (444261319/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (35828331/100000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (178244353/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (107783999/312500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14707890024294866773/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (230818011126560697/8000000000000000) := imul_nn (14707890024294866773/512000000000000000) (230818011126560697/8000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1884083/524288) (1950285/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7489/2048) (33101/524288) (by norm_num) hx8
  have hc8r : (-9013252479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-418691177/500000000) := cos_encl2 _ (7489/2048) (isub (-9013252479/10000000000) (-418691177/500000000) (imul_py (-1087776233/1250000000) (-1736973231/2000000000) pt76.1 hd8.1 (by norm_num)) (imul_nx (-62208523/2000000000) (62208523/2000000000) pt76.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2738015563/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-136480677/312500000) := sin_encl2 _ (7489/2048) (iadd (-2738015563/5000000000) (-136480677/312500000) (imul_py (-2463307913/5000000000) (-1229199241/2500000000) pt76.2 hd8.1 (by norm_num)) (imul_nx (-5494153/100000000) (5494153/100000000) pt76.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9013252479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-418691177/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2738015563/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-136480677/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-355118113/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-772916871/5000000000) := imul_px (-355118113/2000000000) (-772916871/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-8630127/80000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-201558043/2500000000) := imul_px (-8630127/80000000) (-201558043/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (44571603/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1018499679/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (140735531/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (660713949/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2814475/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3014521/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3885242358873115933/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (243891928084419321/8000000000000000) := imul_nn (3885242358873115933/128000000000000000) (243891928084419321/8000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1368513/262144) (1403455/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2707/512) (17471/262144) (by norm_num) hx9
  have hc9r : (4864534287/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1498848881/2500000000) := cos_encl2 _ (2707/512) (isub (4864534287/10000000000) (1498848881/2500000000) (imul_nn (5423928543/10000000000) (1359000317/2500000000) pt77.1 hd9.1 (by norm_num)) (imul_nx (-34962141/625000000) (34962141/625000000) pt77.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-109446677/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8012511559/10000000000) := sin_encl2 _ (2707/512) (iadd (-109446677/125000000) (-8012511559/10000000000) (imul_py (-1049180411/1250000000) (-8374802431/10000000000) pt77.2 hd9.1 (by norm_num)) (imul_px (-45286359/1250000000) (45286359/1250000000) pt77.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4864534287/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1498848881/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-109446677/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8012511559/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (204013439/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1077249391/10000000000) := imul_nn (204013439/2500000000) (1077249391/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-196653191/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1344145147/10000000000) := imul_px (-196653191/1250000000) (-1344145147/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (630884893/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3114248749/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-869547873/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1298710649/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2583565/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2776325/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1628618436274026703/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (127793472661219059/4000000000000000) := imul_nn (1628618436274026703/51200000000000000) (127793472661219059/4000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (412115/1048576) (558637/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (237/512) (73261/1048576) (by norm_num) hx10
  have hc10r : (8613833881/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9259636869/10000000000) := cos_encl2 _ (237/512) (isub (8613833881/10000000000) (9259636869/10000000000) (imul_nn (8925816067/10000000000) (8947654683/10000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-155991093/5000000000) (155991093/5000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1914659181/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2545255497/5000000000) := sin_encl2 _ (237/512) (iadd (1914659181/5000000000) (2545255497/5000000000) (imul_nn (556808169/1250000000) (1116341001/2500000000) pt78.2 hd10.1 (by norm_num)) (imul_px (-62514699/1000000000) (62514699/1000000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8613833881/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9259636869/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1914659181/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2545255497/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (132646559/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1532301983/10000000000) := imul_nn (132646559/1000000000) (1532301983/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (9213847/156250000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (105298407/1250000000) := imul_nn (9213847/156250000) (105298407/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (161764711/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1161637683/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-55972333/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (428219581/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1195523/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1288553/8388608) := rpow_mid 11 (by norm_num) rp80 rp81 h1 h2
  have hx11r : (8480156632248125341/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (266166375280718193/8000000000000000) := imul_nn (8480156632248125341/256000000000000000) (266166375280718193/8000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (448155/262144) (486245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1825/1024) (19045/262144) (by norm_num) hx11
  have hc11r : (-2808916031/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1382715657/10000000000) := cos_encl2 _ (1825/1024) (isub (-2808916031/10000000000) (-1382715657/10000000000) (imul_py (-2098585009/10000000000) (-2093046679/10000000000) pt79.1 hd11.1 (by norm_num)) (imul_px (-355165511/5000000000) (355165511/5000000000) pt79.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9599050469/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2482445447/2500000000) := sin_encl2 _ (1825/1024) (iadd (9599050469/10000000000) (2482445447/2500000000) (imul_nn (9751514579/10000000000) (4888658839/5000000000) pt79.2 hd11.1 (by norm_num)) (imul_nx (-15246411/1000000000) (15246411/1000000000) pt79.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2808916031/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1382715657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9599050469/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2482445447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-86294107/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-98530553/5000000000) := imul_px (-86294107/2000000000) (-98530553/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (136803217/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (762644417/5000000000) := imul_nn (136803217/1000000000) (762644417/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2156764841/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2224744813/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (217634101/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3666386739/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2227843/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1203871/8388608) := rpow_mid 12 (by norm_num) rp83 rp84 h1 h2
  have hx12r : (17575744733943896599/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (275824638126567123/8000000000000000) := imul_nn (17575744733943896599/512000000000000000) (275824638126567123/8000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (763225/262144) (802727/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (6117/2048) (19751/262144) (by norm_num) hx12
  have hc12r : (-9996610199/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-486813321/500000000) := cos_encl2 _ (6117/2048) (isub (-9996610199/10000000000) (-486813321/500000000) (imul_py (-988046049/1000000000) (-9852416129/10000000000) pt82.1 hd12.1 (by norm_num)) (imul_px (-116149709/10000000000) (116149709/10000000000) pt82.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (792780393/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (457204903/2000000000) := sin_encl2 _ (6117/2048) (iadd (792780393/10000000000) (457204903/2000000000) (imul_nn (307442931/2000000000) (1541590253/10000000000) pt82.2 hd12.1 (by norm_num)) (imul_nx (-372217131/5000000000) (372217131/5000000000) pt82.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9996610199/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-486813321/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (792780393/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (457204903/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-358659897/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1292876779/10000000000) := imul_px (-358659897/2500000000) (-1292876779/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (52636571/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (328073337/10000000000) := imul_nn (52636571/5000000000) (328073337/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (722125253/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3156612847/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1193443647/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (998615019/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-690509061/10000000000) (-33849621/2500000000) hM hS12 (by norm_num)
  have e2 := imul_nn (8243385659/5000000000) (11084626711/2000000000) hT hI12 (by norm_num)
  have e3 := icmul (-1075979691/625000000) (-3878630337/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-1419412799/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (39773213723/10000000000) := iadd (-1419412799/10000000000) (39773213723/10000000000) (iadd (15796262257/10000000000) (55287735071/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9975765457/10000000000) (43798003253/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-436894071/5000000000) (-223770683/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (157909713/1250000000) (984220011/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (195708003/312500000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (43408513691/10000000000) := isub (195708003/312500000) (43408513691/10000000000) (isub (509976807/500000000) (8934358279/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (25/32) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (9/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (60603599/2500000000) (31382741/1000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (290858177/2000000000) (4552017551/10000000000) hT hi12 (by norm_num)
  have hY := iadd (1696705281/10000000000) (4865844961/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4976406071/2500000000) (-17860385659/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-71766043/10000000000) (-9869357/5000000000) hM hi12 (by norm_num)
  have hYI := isub (-1988588557/1000000000) (-555894363/312500000) v1 v2 (by norm_num)
  have hm := imul_py (-91/512) (-75/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-98659/512) (-954927997589/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (19426574707/2500000000) (555/64) hT h2s (by norm_num)
  have g1 := imul_nx (246920846739/10000000000) (55289104341/2000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (818038623/10000000000) (284501097/1000000000) hwi hi12 (by norm_num)
  have hZ := iadd (123869442681/5000000000) (11171621307/400000000) g1 g2 (by norm_num)
  have g3 := imul_px (-6220507589/5000000000) (-10046466933/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-15804388357/2500000000) (-20105654137/10000000000) hw hi12 (by norm_num)
  have hZI := isub (7664638959/10000000000) (10634217299/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-1065963177/5000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (2554023667/625000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (15210192563/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (53720700133/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_zero
  have hdI : (15210192563/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (25/32) (13/16) (111/8) (1203871/8388608) (0) (15210192563/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (3521/256) ≤ t) (h4 : t ≤ (7073/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3521/256) ≤ t ∧ t ≤ (7073/512) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp85 rp86 h1 h2
  have hx2r : (1220285611374144147/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2451315004053389441/256000000000000000) := imul_nn (1220285611374144147/128000000000000000) (2451315004053389441/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3408181/1048576) (3452619/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1675/512) (22219/1048576) (by norm_num) hx2
  have hc2r : (-9943205569/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9886086819/10000000000) := cos_encl2 _ (1675/512) (isub (-9943205569/10000000000) (-9886086819/10000000000) (imul_py (-4957879623/5000000000) (-4956766571/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-27446323/10000000000) (27446323/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1505379631/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-542432559/5000000000) := sin_encl2 _ (1675/512) (iadd (-1505379631/10000000000) (-542432559/5000000000) (imul_py (-129526777/1000000000) (-1294976979/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-210111861/10000000000) (210111861/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9943205569/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9886086819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1505379631/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-542432559/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2830803129/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5390425357/10000000000) := imul_px (-2830803129/5000000000) (-5390425357/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-857154837/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-591526713/10000000000) := imul_px (-857154837/10000000000) (-591526713/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2169196871/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4609574643/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-857154837/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-591526713/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp87 rp88 h1 h2
  have hx3r : (1934106934198566869/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7770484717755829927/512000000000000000) := imul_nn (1934106934198566869/128000000000000000) (7770484717755829927/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2667407/1048576) (2737265/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2639/1024) (34929/1048576) (by norm_num) hx3
  have hc3r : (-4313527919/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4132988789/5000000000) := cos_encl2 _ (2639/1024) (isub (-4313527919/5000000000) (-4132988789/5000000000) (imul_py (-1689772091/2000000000) (-8444172961/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-178195383/10000000000) (178195383/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2532528129/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5630902309/10000000000) := sin_encl2 _ (2639/1024) (iadd (2532528129/5000000000) (5630902309/10000000000) (imul_nn (5346495321/10000000000) (2674731623/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-281439063/10000000000) (281439063/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4313527919/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4132988789/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2532528129/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5630902309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3533472549/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1580458017/5000000000) := imul_px (-3533472549/10000000000) (-1580458017/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1936881317/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2306306939/10000000000) := imul_nn (1936881317/10000000000) (2306306939/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (804921193/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1448658609/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (13496581/125000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (857390113/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp89 rp90 h1 h2
  have hx4r : (2440571222749925559/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (490263000810363847/25600000000000000) := imul_nn (2440571222749925559/128000000000000000) (490263000810363847/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (227759/1048576) (315985/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (531/2048) (44113/1048576) (by norm_num) hx4
  have hc4r : (9549343149/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1221701697/1250000000) := cos_encl2 _ (531/2048) (isub (9549343149/10000000000) (1221701697/1250000000) (imul_nn (4828600829/5000000000) (9665755067/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-107858509/10000000000) (107858509/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (107745977/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2970454027/10000000000) := sin_encl2 _ (531/2048) (iadd (107745977/500000000) (2970454027/10000000000) (imul_nn (640388099/2500000000) (2563821171/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-50829107/1250000000) (50829107/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9549343149/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1221701697/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (107745977/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2970454027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (113561419/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (792175931/2500000000) := imul_nn (113561419/400000000) (792175931/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (320330567/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (481525521/5000000000) := imul_nn (320330567/5000000000) (481525521/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (910989167/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4617362333/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (860193807/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (669457817/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp91 rp92 h1 h2
  have hx5r : (5666830889677181007/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1138355435465268427/51200000000000000) := imul_nn (5666830889677181007/256000000000000000) (1138355435465268427/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3446145/1048576) (3548799/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6831/2048) (51327/1048576) (by norm_num) hx5
  have hc5r : (-9906983969/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1941326409/2000000000) := cos_encl2 _ (6831/2048) (isub (-9906983969/10000000000) (-1941326409/2000000000) (imul_py (-2453171469/2500000000) (-4900465069/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-94298093/10000000000) (94298093/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1203384989/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-288763/2000000) := sin_encl2 _ (6831/2048) (iadd (-1203384989/5000000000) (-288763/2000000) (imul_py (-385289289/2000000000) (-1924138533/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-480323533/10000000000) (480323533/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9906983969/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1941326409/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1203384989/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-288763/2000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1339672183/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2373939013/10000000000) := imul_px (-1339672183/5000000000) (-2373939013/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-26036443/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-353112051/10000000000) := imul_px (-26036443/400000000) (-353112051/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (482306151/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (56085583/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1069476539/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2324719217/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp93 rp94 h1 h2
  have hx6r : (6308785091148693041/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2534622945171265597/102400000000000000) := imul_nn (6308785091148693041/256000000000000000) (2534622945171265597/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (759387/131072) (773669/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (11977/2048) (7141/131072) (by norm_num) hx6
  have hc6r : (441272947/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9298139463/10000000000) := cos_encl2 _ (11977/2048) (isub (441272947/500000000) (9298139463/10000000000) (imul_nn (9055069821/10000000000) (4534264291/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-229610881/10000000000) (229610881/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4708540893/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1857075961/5000000000) := sin_encl2 _ (11977/2048) (iadd (-4708540893/10000000000) (-1857075961/5000000000) (imul_py (-842894759/2000000000) (-210410951/500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-247033549/5000000000) (247033549/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (441272947/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9298139463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4708540893/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1857075961/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (14376217/78125000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1084222703/5000000000) := imul_nn (14376217/78125000) (1084222703/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1098092141/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-387210351/5000000000) := imul_px (-1098092141/10000000000) (-387210351/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1402384039/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2205934363/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-14307801/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (310059703/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp95 rp96 h1 h2
  have hx7r : (6851549634820468459/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3440855621068632723/128000000000000000) := imul_nn (6851549634820468459/256000000000000000) (3440855621068632723/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (855079/524288) (916953/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3461/2048) (30937/524288) (by norm_num) hx7
  have hc7r : (-1774527081/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150167847/2500000000) := cos_encl2 _ (3461/2048) (isub (-1774527081/10000000000) (-150167847/2500000000) (imul_py (-148579239/1250000000) (-1186564557/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-585893169/10000000000) (585893169/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4920840799/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999244663/10000000000) := sin_encl2 _ (3461/2048) (iadd (4920840799/5000000000) (9999244663/10000000000) (imul_nn (4955910043/5000000000) (397164247/400000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-8767311/1250000000) (8767311/1250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1774527081/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-150167847/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4920840799/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9999244663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-36512437/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1709999/156250000) := imul_px (-36512437/1000000000) (-1709999/156250000) hp7 hc7 (by norm_num)
  have hi7 : (1793115227/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (514357873/2500000000) := imul_nn (1793115227/10000000000) (514357873/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (609910927/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (430242879/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (14115997/80000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3607730007/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 8 (by norm_num) rp97 rp98 h1 h2
  have hx8r : (7321713668251410421/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14707890024307782071/512000000000000000) := imul_nn (7321713668251410421/256000000000000000) (14707890024307782071/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3636147/1048576) (3768397/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7231/2048) (66125/1048576) (by norm_num) hx8
  have hc8r : (-9491515119/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4497290427/5000000000) := cos_encl2 _ (7231/2048) (isub (-9491515119/10000000000) (-4497290427/5000000000) (imul_py (-2313061631/2500000000) (-9233849449/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-47853719/2000000000) (47853719/2000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2188829987/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3203190577/10000000000) := sin_encl2 _ (7231/2048) (iadd (-2188829987/5000000000) (-3203190577/10000000000) (imul_py (-474274681/1250000000) (-3786653103/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-291731263/5000000000) (291731263/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9491515119/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4497290427/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2188829987/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3203190577/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1752165897/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1458064599/10000000000) := imul_px (-1752165897/10000000000) (-1458064599/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-161626177/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-519252521/10000000000) := imul_px (-161626177/2000000000) (-519252521/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (687477811/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2844364191/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (47818437/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1544238743/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (175905/1048576) := rpow_mid 9 (by norm_num) rp99 rp100 h1 h2
  have hx9r : (1934106934199383741/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15540969435505386103/512000000000000000) := imul_nn (1934106934199383741/64000000000000000) (15540969435505386103/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5334815/1048576) (5474529/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2639/512) (69857/1048576) (by norm_num) hx9
  have hc9r : (458118431/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2439429573/5000000000) := cos_encl2 _ (2639/512) (isub (458118431/1250000000) (2439429573/5000000000) (imul_nn (4267157997/10000000000) (4276648597/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-602210549/10000000000) (602210549/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9324287561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1746879989/2000000000) := sin_encl2 _ (2639/512) (iadd (-9324287561/10000000000) (-1746879989/2000000000) (imul_py (-1807874739/2000000000) (-9019313811/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-142456933/5000000000) (142456933/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (458118431/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2439429573/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9324287561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1746879989/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (133981573/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (818458289/10000000000) := imul_nn (133981573/2500000000) (818458289/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-97762871/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1277233753/10000000000) := imul_px (-97762871/625000000) (-1277233753/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1223404103/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (45785281/125000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-151959299/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1811243733/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2237275/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291785/8388608) := rpow_mid 10 (by norm_num) rp101 rp102 h1 h2
  have hx10r : (810740211242874031/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8143092181376598237/256000000000000000) := imul_nn (810740211242874031/25600000000000000) (8143092181376598237/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (132881/524288) (206063/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (331/1024) (36591/524288) (by norm_num) hx10
  have hc10r : (4618661951/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9703793871/10000000000) := cos_encl2 _ (331/1024) (isub (4618661951/5000000000) (9703793871/10000000000) (imul_nn (4729506151/5000000000) (9482105471/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-554221/25000000) (554221/25000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (626728961/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3838198163/10000000000) := sin_encl2 _ (331/1024) (iadd (626728961/2500000000) (3838198163/10000000000) (imul_nn (633737799/2000000000) (794106253/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-661773151/10000000000) (661773151/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4618661951/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9703793871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (626728961/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3838198163/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1231815447/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1494314119/10000000000) := imul_nn (1231815447/10000000000) (1494314119/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (66860439/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (23642191/400000000) := imul_nn (66860439/2000000000) (23642191/400000000) hp10 hs10 (by norm_num)
  have hS10 : (49104391/200000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5157136599/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-273535001/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (600574627/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2058263/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2391051/16777216) := rpow_mid 11 (by norm_num) rp104 rp105 h1 h2
  have hx11r : (4221494627759882557/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16960313264509187199/512000000000000000) := imul_nn (4221494627759882557/128000000000000000) (16960313264509187199/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1640493/1048576) (1792979/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3353/2048) (76243/1048576) (by norm_num) hx11
  have hc11r : (-55565043/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (15910583/2500000000) := cos_encl2 _ (3353/2048) (isub (-55565043/400000000) (15910583/2500000000) (imul_py (-41476187/625000000) (-661864751/10000000000) pt103.1 hd11.1 (by norm_num)) (imul_px (-725507083/10000000000) (725507083/10000000000) pt103.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (990332763/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10026208591/10000000000) := sin_encl2 _ (3353/2048) (iadd (990332763/1000000000) (10026208591/10000000000) (imul_nn (398063201/400000000) (2494489049/2500000000) pt103.2 hd11.1 (by norm_num)) (imul_nx (-9650479/2000000000) (9650479/2000000000) pt103.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-55565043/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (15910583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (990332763/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (10026208591/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-197975117/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (4535081/5000000000) := imul_px (-197975117/10000000000) (4535081/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (607480193/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (285782529/2000000000) := imul_nn (607480193/5000000000) (285782529/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (2257244433/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5166206761/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (188285077/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3831211153/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-121082971/1250000000) (-141077777/5000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (6474138243/5000000000) (26463043443/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (-2177726287/10000000000) (49885891/5000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (9801886431/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (26371851557/5000000000) := iadd (9801886431/10000000000) (26371851557/5000000000) (iadd (5989806359/5000000000) (13160982833/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15522964157/5000000000) (35684160567/5000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-179588023/2500000000) (-117678173/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (6682282123/5000000000) (3143607819/2000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (482673981/312500000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (2936105449/500000000) := isub (482673981/312500000) (2936105449/500000000) (isub (31163606487/10000000000) (36043336613/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-106291/625000000) (7424067/2000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (8355225623/5000000000) (3947929351/2000000000) hT hi11 (by norm_num)
  have hY := iadd (1670875059/1000000000) (1977676709/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1367458987/5000000000) (978901/78125000) hT hr11 (by norm_num)
  have v2 := imul_py (-267921121/10000000000) (-4745939/312500000) hM hi11 (by norm_num)
  have hYI := isub (-1291523963/5000000000) (393220449/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-21/128) (-13/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1910031776429/10000000000) (-1892714996337/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (42980957031/5000000000) (51804199219/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-433107441/2500000000) (18906938221/5000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (10444032029/10000000000) (7402367533/5000000000) hwi hi11 (by norm_num)
  have hZ := iadd (1742320453/2000000000) (13154652877/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2051188481/10000000000) (2936703/312500000) hwi hr11 (by norm_num)
  have g4 := imul_py (-27292685577/1000000000) (-229957374253/10000000000) hw hi11 (by norm_num)
  have hZI := isub (56976546443/2500000000) (136510415133/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-640629/312500000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (43738236/9765625) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (848775959/500000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (62081972567/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_zero
  have hdI : (848775959/500000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (13/16) (7/8) (7073/512) (2391051/16777216) (0) (848775959/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (27/32)) (h3 : (7073/512) ≤ t) (h4 : t ≤ (111/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7073/512) ≤ t ∧ t ≤ (111/8) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-5/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9348151/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp106 rp107 h1 h2
  have hx2r : (2451315004046953011/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (38469668521126287/4000000000000000) := imul_nn (2451315004046953011/256000000000000000) (38469668521126287/4000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (863047/262144) (874169/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3393/1024) (5561/262144) (by norm_num) hx2
  have hc2r : (-988892631/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1962828531/2000000000) := cos_encl2 _ (3393/1024) (isub (-988892631/1000000000) (-1962828531/2000000000) (imul_py (-492632147/500000000) (-394017041/400000000) pt70.1 hd2.1 (by norm_num)) (imul_nx (-3628337/1000000000) (3628337/1000000000) pt70.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1919397349/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-750496897/5000000000) := sin_encl2 _ (3393/1024) (iadd (-1919397349/10000000000) (-750496897/5000000000) (imul_py (-1710387997/10000000000) (-855001573/5000000000) pt70.2 hd2.1 (by norm_num)) (imul_nx (-26126169/1250000000) (26126169/1250000000) pt70.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-988892631/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1962828531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1919397349/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-750496897/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1407674987/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-341773359/625000000) := imul_px (-1407674987/2500000000) (-341773359/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-218578847/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-209085891/2500000000) := imul_px (-218578847/2000000000) (-209085891/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1092325013/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (283226641/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-218578847/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-209085891/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6639703/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp108 rp109 h1 h2
  have hx3r : (3885242358871474997/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (121945964042258889/8000000000000000) := imul_nn (3885242358871474997/256000000000000000) (121945964042258889/8000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1368513/524288) (1403455/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2707/1024) (17471/524288) (by norm_num) hx3
  have hc3r : (-8944401483/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1077643901/1250000000) := cos_encl2 _ (2707/1024) (isub (-8944401483/10000000000) (-1077643901/1250000000) (imul_py (-8785215213/10000000000) (-4390168739/5000000000) pt71.1 hd3.1 (by norm_num)) (imul_px (-15918627/1000000000) (15918627/1000000000) pt71.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4481623139/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5069779959/10000000000) := sin_encl2 _ (2707/1024) (iadd (4481623139/10000000000) (5069779959/10000000000) (imul_nn (1193593849/2500000000) (2388513851/5000000000) pt71.2 hd3.1 (by norm_num)) (imul_nx (-292752257/10000000000) (292752257/10000000000) pt71.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8944401483/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1077643901/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4481623139/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5069779959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-366345109/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1705941067/5000000000) := imul_px (-366345109/1000000000) (-1705941067/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (35472687/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (8305929/40000000) := imul_nn (35472687/200000000) (8305929/40000000) hp3 hs3 (by norm_num)
  have hS3 : (352924481/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (559872061/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (136148023/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (620069343/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5208727/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp110 rp111 h1 h2
  have hx4r : (4902630008097194967/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7693933704220329/400000000000000) := imul_nn (4902630008097194967/256000000000000000) (7693933704220329/400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (157937/524288) (201999/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (703/2048) (22031/524288) (by norm_num) hx4
  have hc4r : (9266880099/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2389511111/2500000000) := cos_encl2 _ (703/2048) (isub (9266880099/10000000000) (2389511111/2500000000) (imul_nn (2352076357/2500000000) (1883323823/2000000000) pt72.1 hd4.1 (by norm_num)) (imul_px (-141425329/10000000000) (141425329/10000000000) pt72.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1483468941/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1880648491/5000000000) := sin_encl2 _ (703/2048) (iadd (1483468941/5000000000) (1880648491/5000000000) (imul_nn (336263173/1000000000) (1682801567/5000000000) pt72.2 hd4.1 (by norm_num)) (imul_px (-49461731/1250000000) (49461731/1250000000) pt72.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9266880099/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2389511111/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1483468941/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1880648491/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (719258913/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1549407023/5000000000) := imul_nn (719258913/2500000000) (1549407023/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (921128359/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (48778011/400000000) := imul_nn (921128359/10000000000) (48778011/400000000) hp4 hs4 (by norm_num)
  have hS4 : (1791442307/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (527319771/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (800934237/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2459588961/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2157415/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp112 rp113 h1 h2
  have hx5r : (11383554354639790191/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (17864760828028389/800000000000000) := imul_nn (11383554354639790191/512000000000000000) (17864760828028389/800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (221763/65536) (228157/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (3515/1024) (3197/65536) (by norm_num) hx5
  have hc5r : (-971947711/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-942813273/1000000000) := cos_encl2 _ (3515/1024) (isub (-971947711/1000000000) (-942813273/1000000000) (imul_py (-9579504049/10000000000) (-9568105791/10000000000) pt73.1 hd5.1 (by norm_num)) (imul_nx (-139973061/10000000000) (139973061/10000000000) pt73.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-333664899/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2398613467/10000000000) := sin_encl2 _ (3515/1024) (iadd (-333664899/1000000000) (-2398613467/10000000000) (imul_py (-2869338283/10000000000) (-1432962087/5000000000) pt73.2 hd5.1 (by norm_num)) (imul_nx (-467310707/10000000000) (467310707/10000000000) pt73.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-971947711/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-942813273/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-333664899/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2398613467/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4205813/16000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2424764033/10000000000) := imul_px (-4205813/16000000) (-2424764033/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-180479381/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-154221197/2500000000) := imul_px (-180479381/2000000000) (-154221197/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (954251489/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (358758827/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (699471569/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1842704173/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1849799/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp114 rp115 h1 h2
  have hx6r : (12673114725843426833/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (39777060216882579/1600000000000000) := imul_nn (12673114725843426833/512000000000000000) (39777060216882579/1600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (193417/32768) (196983/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (1525/256) (1783/32768) (by norm_num) hx6
  have hc6r : (9284452641/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9647155901/10000000000) := cos_encl2 _ (1525/256) (isub (9284452641/10000000000) (9647155901/10000000000) (imul_nn (9458792593/10000000000) (9472815949/10000000000) pt74.1 hd6.1 (by norm_num)) (imul_nx (-10896247/625000000) (10896247/625000000) pt74.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1859732499/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1341918079/5000000000) := sin_encl2 _ (1525/256) (iadd (-1859732499/5000000000) (-1341918079/5000000000) (imul_py (-1602011081/5000000000) (-1599639497/5000000000) pt74.2 hd6.1 (by norm_num)) (imul_px (-128860709/2500000000) (128860709/2500000000) pt74.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9284452641/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9647155901/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1859732499/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1341918079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (204734459/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (562460129/2500000000) := imul_nn (204734459/1000000000) (562460129/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-433713477/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-118364273/2000000000) := imul_px (-433713477/5000000000) (-118364273/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (3001596079/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4043634651/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-33591077/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (156360351/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3248389/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp116 rp117 h1 h2
  have hx7r : (13763422484261622667/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (53999006636309661/2000000000000000) := imul_nn (13763422484261622667/512000000000000000) (53999006636309661/2000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (229175/131072) (244681/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (1851/1024) (7753/131072) (by norm_num) hx7
  have hc7r : (-146056569/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-44175813/250000000) := cos_encl2 _ (1851/1024) (isub (-146056569/500000000) (-44175813/250000000) (imul_py (-2346134117/10000000000) (-2342029783/10000000000) pt75.1 hd7.1 (by norm_num)) (imul_px (-574997263/10000000000) (574997263/10000000000) pt75.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (298909573/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4929831507/5000000000) := sin_encl2 _ (1851/1024) (iadd (298909573/312500000) (4929831507/5000000000) (imul_nn (4851940901/5000000000) (2430221887/2500000000) pt75.2 hd7.1 (by norm_num)) (imul_nx (-69387733/5000000000) (69387733/5000000000) pt75.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-146056569/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-44175813/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (298909573/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4929831507/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-601048169/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-342131197/10000000000) := imul_px (-601048169/10000000000) (-342131197/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (231498377/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1014355677/5000000000) := imul_nn (231498377/1250000000) (1014355677/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (240054791/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1850751727/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1684031631/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1639797081/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2902267/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 8 (by norm_num) rp118 rp119 h1 h2
  have hx8r : (14707890024294866773/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (230818011126560697/8000000000000000) := imul_nn (14707890024294866773/512000000000000000) (230818011126560697/8000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1884083/524288) (1950285/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7489/2048) (33101/524288) (by norm_num) hx8
  have hc8r : (-9013252479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-418691177/500000000) := cos_encl2 _ (7489/2048) (isub (-9013252479/10000000000) (-418691177/500000000) (imul_py (-1087776233/1250000000) (-1736973231/2000000000) pt76.1 hd8.1 (by norm_num)) (imul_nx (-62208523/2000000000) (62208523/2000000000) pt76.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2738015563/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-136480677/312500000) := sin_encl2 _ (7489/2048) (iadd (-2738015563/5000000000) (-136480677/312500000) (imul_py (-2463307913/5000000000) (-1229199241/2500000000) pt76.2 hd8.1 (by norm_num)) (imul_nx (-5494153/100000000) (5494153/100000000) pt76.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9013252479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-418691177/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2738015563/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-136480677/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1663876991/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1448575957/10000000000) := imul_px (-1663876991/10000000000) (-1448575957/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1010893927/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-755507211/10000000000) := imul_px (-1010893927/10000000000) (-755507211/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (736670919/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2252927497/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (84142213/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2524086951/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1313855/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (175905/1048576) := rpow_mid 9 (by norm_num) rp120 rp121 h1 h2
  have hx9r : (3885242358873115933/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (243891928084419321/8000000000000000) := imul_nn (3885242358873115933/128000000000000000) (243891928084419321/8000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1368513/262144) (1403455/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2707/512) (17471/262144) (by norm_num) hx9
  have hc9r : (4864534287/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1498848881/2500000000) := cos_encl2 _ (2707/512) (isub (4864534287/10000000000) (1498848881/2500000000) (imul_nn (5423928543/10000000000) (1359000317/2500000000) pt77.1 hd9.1 (by norm_num)) (imul_nx (-34962141/625000000) (34962141/625000000) pt77.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-109446677/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8012511559/10000000000) := sin_encl2 _ (2707/512) (iadd (-109446677/125000000) (-8012511559/10000000000) (imul_py (-1049180411/1250000000) (-8374802431/10000000000) pt77.2 hd9.1 (by norm_num)) (imul_px (-45286359/1250000000) (45286359/1250000000) pt77.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4864534287/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1498848881/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-109446677/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8012511559/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (761901461/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (201152811/2000000000) := imul_nn (761901461/10000000000) (201152811/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-734413823/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2007919/16000000) := imul_px (-734413823/5000000000) (-2007919/16000000) hp9 hs9 (by norm_num)
  have hS9 : (74928619/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (101834111/312500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-397844971/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (158642197/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1202097/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291785/8388608) := rpow_mid 10 (by norm_num) rp122 rp123 h1 h2
  have hx10r : (1628618436274026703/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (127793472661219059/4000000000000000) := imul_nn (1628618436274026703/51200000000000000) (127793472661219059/4000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (412115/1048576) (558637/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (237/512) (73261/1048576) (by norm_num) hx10
  have hc10r : (8613833881/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9259636869/10000000000) := cos_encl2 _ (237/512) (isub (8613833881/10000000000) (9259636869/10000000000) (imul_nn (8925816067/10000000000) (8947654683/10000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-155991093/5000000000) (155991093/5000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1914659181/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2545255497/5000000000) := sin_encl2 _ (237/512) (iadd (1914659181/5000000000) (2545255497/5000000000) (imul_nn (556808169/1250000000) (1116341001/2500000000) pt78.2 hd10.1 (by norm_num)) (imul_px (-62514699/1000000000) (62514699/1000000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8613833881/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9259636869/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1914659181/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2545255497/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1234372123/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1425917151/10000000000) := imul_nn (1234372123/10000000000) (1425917151/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (109749129/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (7839019/100000000) := imul_nn (109749129/2000000000) (7839019/100000000) hp10 hs10 (by norm_num)
  have hS10 : (2732944503/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4684608703/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-246944297/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (513259869/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-219591033/2500000000) (-213511289/5000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-3426352121/10000000000) (2848592273/1000000000) hT hI10 (by norm_num)
  have e3 := icmul (1234372123/1000000000) (1425917151/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (8039004977/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (21159035831/5000000000) := iadd (8039004977/10000000000) (21159035831/5000000000) (iadd (-4304716253/10000000000) (3507362519/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (37754133729/10000000000) (12999789151/2000000000) hT hS10 (by norm_num)
  have f2 := imul_nx (-192472451/5000000000) (5787757/1250000000) hM hI10 (by norm_num)
  have f3 := icmul (109749129/200000000) (7839019/10000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (29868812673/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (59896434207/10000000000) := isub (29868812673/10000000000) (59896434207/10000000000) (isub (37707831673/10000000000) (65383890657/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (27/32) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-133679733/5000000000) (-48217661/2500000000) hM hr10 (by norm_num)
  have u2 := imul_nn (758062099/1000000000) (10876638863/10000000000) hT hi10 (by norm_num)
  have hY := iadd (1828315381/2500000000) (10683768219/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (17052175831/10000000000) (19784600471/10000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-146981607/10000000000) (-85741507/10000000000) hM hi10 (by norm_num)
  have hYI := isub (8568958669/5000000000) (9965791039/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-81/512) (-65/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-98649/512) (-954830341339/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (86340332031/10000000000) (1221/128) hT h2s (by norm_num)
  have g1 := imul_py (-274736916073/10000000000) (-58930797777/2500000000) hw hr10 (by norm_num)
  have g2 := imul_nn (2368944059/5000000000) (3738844609/5000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-53999805591/2000000000) (-22824550189/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (5328804947/5000000000) (1700239103/1250000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-37759344987/2500000000) (-3274743697/312500000) hw hi10 (by norm_num)
  have hZI := isub (57724704099/5000000000) (41159823193/2500000000) g3 g4 (by norm_num)
  have hPR2 : (447128967/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (36759395051/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4173020007/2000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (10539893929/2000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (447128967/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4173020007/2000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (13/16) (27/32) (111/8) (1291785/8388608) (447128967/10000000000) (4173020007/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

end RB2_G4x_c63
end EM

#print axioms EM.RB2_G4x_c63.tile0
#print axioms EM.RB2_G4x_c63.tile1
#print axioms EM.RB2_G4x_c63.tile2
#print axioms EM.RB2_G4x_c63.tile3
#print axioms EM.RB2_G4x_c63.tile4
#print axioms EM.RB2_G4x_c63.tile5
