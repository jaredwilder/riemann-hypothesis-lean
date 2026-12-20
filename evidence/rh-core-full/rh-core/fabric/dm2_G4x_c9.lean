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
namespace RB2_G4x_c9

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

theorem pt0 : ((-9788475631/10000000000) ≤ Real.cos (1503/512) ∧ Real.cos (1503/512) ≤ (-978847563/1000000000)) ∧ ((1022954647/5000000000) ≤ Real.sin (1503/512) ∧ Real.sin (1503/512) ≤ (409181859/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4565606289/10000000000) ≤ Real.cos (1047/512) ∧ Real.cos (1047/512) ≤ (-285350393/625000000)) ∧ ((8896923019/10000000000) ≤ Real.sin (1047/512) ∧ Real.sin (1047/512) ≤ (444846151/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9162851031/10000000000) ≤ Real.cos (1503/256) ∧ Real.cos (1503/256) ≤ (1145356379/1250000000)) ∧ ((-2002633327/5000000000) ≤ Real.sin (1503/256) ∧ Real.sin (1503/256) ≤ (-4005266653/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 19 32 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 18 32 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8331989591/10000000000) ≤ Real.cos (2617/1024) ∧ Real.cos (2617/1024) ≤ (-833198959/1000000000)) ∧ ((5529733217/10000000000) ≤ Real.sin (2617/1024) ∧ Real.sin (2617/1024) ≤ (2764866609/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 19 32 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 18 32 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((2648802839/10000000000) ≤ Real.cos (1275/256) ∧ Real.cos (1275/256) ≤ (66220071/250000000)) ∧ ((-9642813051/10000000000) ≤ Real.sin (1275/256) ∧ Real.sin (1275/256) ≤ (-192856261/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 19 32 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 18 32 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((7333508437/10000000000) ≤ Real.cos (1531/2048) ∧ Real.cos (1531/2048) ≤ (3666754219/5000000000)) ∧ ((1359700761/2000000000) ≤ Real.sin (1531/2048) ∧ Real.sin (1531/2048) ≤ (3399251903/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 19 32 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 18 32 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-8149489917/10000000000) ≤ Real.cos (323/128) ∧ Real.cos (323/128) ≤ (-2037372479/2500000000)) ∧ ((2897663459/5000000000) ≤ Real.sin (323/128) ∧ Real.sin (323/128) ≤ (5795326919/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 19 32 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 18 32 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-1166209569/2000000000) ≤ Real.cos (1047/256) ∧ Real.cos (1047/256) ≤ (-1457761961/2500000000)) ∧ ((-8123969537/10000000000) ≤ Real.sin (1047/256) ∧ Real.sin (1047/256) ≤ (-7933564/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 19 32 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 18 32 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 20 32 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 19 32 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 20 32 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 19 32 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 20 32 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 19 32 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 20 32 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 19 32 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 20 32 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 19 32 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt38 : ((-1973146727/2000000000) ≤ Real.cos (3049/1024) ∧ Real.cos (3049/1024) ≤ (-4932866817/5000000000)) ∧ ((102074189/625000000) ≤ Real.sin (3049/1024) ∧ Real.sin (3049/1024) ≤ (65327481/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((-5145920469/10000000000) ≤ Real.cos (1081/512) ∧ Real.cos (1081/512) ≤ (-1286480117/2500000000)) ∧ ((4287175717/5000000000) ≤ Real.sin (1081/512) ∧ Real.sin (1081/512) ≤ (1714870287/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((2366635007/2500000000) ≤ Real.cos (3049/512) ∧ Real.cos (3049/512) ≤ (9466540029/10000000000)) ∧ ((-25175919/78125000) ≤ Real.sin (3049/512) ∧ Real.sin (3049/512) ≤ (-3222517631/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((-353257849/400000000) ≤ Real.cos (2717/1024) ∧ Real.cos (2717/1024) ≤ (-551965389/625000000)) ∧ ((4691008163/10000000000) ≤ Real.sin (2717/1024) ∧ Real.sin (2717/1024) ≤ (1172752041/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((1838238057/5000000000) ≤ Real.cos (5211/1024) ∧ Real.cos (5211/1024) ≤ (735295223/2000000000)) ∧ ((-9299651789/10000000000) ≤ Real.sin (5211/1024) ∧ Real.sin (5211/1024) ≤ (-2324912947/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((6484617161/10000000000) ≤ Real.cos (443/512) ∧ Real.cos (443/512) ≤ (3242308581/5000000000)) ∧ ((7612472677/10000000000) ≤ Real.sin (443/512) ∧ Real.sin (443/512) ≤ (3806236339/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((-4406527321/5000000000) ≤ Real.cos (2713/1024) ∧ Real.cos (2713/1024) ≤ (-8813054641/10000000000)) ∧ ((2362735061/5000000000) ≤ Real.sin (2713/1024) ∧ Real.sin (2713/1024) ≤ (4725470123/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-2349795533/5000000000) ≤ Real.cos (8649/2048) ∧ Real.cos (8649/2048) ≤ (-939918213/2000000000)) ∧ ((-4413440943/5000000000) ≤ Real.sin (8649/2048) ∧ Real.sin (8649/2048) ≤ (-1765376377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((3971887623/5000000000) ≤ Real.cos (11531/2048) ∧ Real.cos (11531/2048) ≤ (7943775247/10000000000)) ∧ ((-6074243561/10000000000) ≤ Real.sin (11531/2048) ∧ Real.sin (11531/2048) ≤ (-151856089/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp47 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 19 32 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 18 32 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 20 32 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 19 32 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-4791176263/5000000000) ≤ Real.cos (365/128) ∧ Real.cos (365/128) ≤ (-383294101/400000000)) ∧ ((1429905597/5000000000) ≤ Real.sin (365/128) ∧ Real.sin (365/128) ≤ (571962239/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 11 16 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 10 16 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-3347246867/10000000000) ≤ Real.cos (979/512) ∧ Real.cos (979/512) ≤ (-1673623433/5000000000)) ∧ ((9423159683/10000000000) ≤ Real.sin (979/512) ∧ Real.sin (979/512) ≤ (2355789921/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 11 16 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 10 16 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((4182147993/5000000000) ≤ Real.cos (365/64) ∧ Real.cos (365/64) ≤ (8364295987/10000000000)) ∧ ((-1096148761/2000000000) ≤ Real.sin (365/64) ∧ Real.sin (365/64) ≤ (-1370185951/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 11 16 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 10 16 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-710383901/1000000000) ≤ Real.cos (4835/2048) ∧ Real.cos (4835/2048) ≤ (-7103839009/10000000000)) ∧ ((281525761/400000000) ≤ Real.sin (4835/2048) ∧ Real.sin (4835/2048) ≤ (3519072013/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 11 16 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 10 16 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((512604191/10000000000) ≤ Real.cos (2439/512) ∧ Real.cos (2439/512) ≤ (16018881/312500000)) ∧ ((-4993426603/5000000000) ≤ Real.sin (2439/512) ∧ Real.sin (2439/512) ≤ (-1997370641/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 11 16 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 10 16 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((8719041643/10000000000) ≤ Real.cos (131/256) ∧ Real.cos (131/256) ≤ (2179760411/2500000000)) ∧ ((4896765547/10000000000) ≤ Real.sin (131/256) ∧ Real.sin (131/256) ≤ (1224191387/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 11 16 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 10 16 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-1938791943/2000000000) ≤ Real.cos (2963/1024) ∧ Real.cos (2963/1024) ≤ (-4846979857/5000000000)) ∧ ((613756113/2500000000) ≤ Real.sin (2963/1024) ∧ Real.sin (2963/1024) ≤ (2455024453/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-198258307/500000000) ≤ Real.cos (1013/512) ∧ Real.cos (1013/512) ≤ (-3965166139/10000000000)) ∧ ((9180275457/10000000000) ≤ Real.sin (1013/512) ∧ Real.sin (1013/512) ≤ (4590137729/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((8794570987/10000000000) ≤ Real.cos (2963/512) ∧ Real.cos (2963/512) ≤ (2198642747/2500000000)) ∧ ((-1189945407/2500000000) ≤ Real.sin (2963/512) ∧ Real.sin (2963/512) ≤ (-4759781627/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-3876568021/5000000000) ≤ Real.cos (2517/1024) ∧ Real.cos (2517/1024) ≤ (-7753136041/10000000000)) ∧ ((6315764523/10000000000) ≤ Real.sin (2517/1024) ∧ Real.sin (2517/1024) ≤ (1578941131/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((1590036009/10000000000) ≤ Real.cos (4989/1024) ∧ Real.cos (4989/1024) ≤ (159003601/1000000000)) ∧ ((-9872780029/10000000000) ≤ Real.sin (4989/1024) ∧ Real.sin (4989/1024) ≤ (-2468195007/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((8080965431/10000000000) ≤ Real.cos (645/1024) ∧ Real.cos (645/1024) ≤ (1010120679/1250000000)) ∧ ((5890500631/10000000000) ≤ Real.sin (645/1024) ∧ Real.sin (645/1024) ≤ (736312579/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (3397/256) ≤ t) (h4 : t ≤ (6825/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3397/256) ≤ t ∧ t ≤ (6825/512) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1177310486179485279/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (94614590146553841/10240000000000000) := imul_nn (1177310486179485279/128000000000000000) (94614590146553841/10240000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3056129/1048576) (3100159/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1503/512) (22015/1048576) (by norm_num) hx2
  have hc2r : (-1228928723/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9743364117/10000000000) := cos_encl2 _ (1503/512) (isub (-1228928723/1250000000) (-9743364117/10000000000) (imul_py (-9788475631/10000000000) (-978631827/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-42954153/10000000000) (42954153/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1839947961/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (2251419713/10000000000) := sin_encl2 _ (1503/512) (iadd (1839947961/10000000000) (2251419713/10000000000) (imul_nn (2045458379/10000000000) (409181859/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-102755209/5000000000) (102755209/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1228928723/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9743364117/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1839947961/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2251419713/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3328567691/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1291226001/2000000000) := imul_px (-3328567691/5000000000) (-1291226001/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (304795733/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (762249549/5000000000) := imul_nn (304795733/2500000000) (762249549/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1671432309/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (708773999/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (304795733/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (762249549/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1865992972301201833/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (299921154806636727/20480000000000000) := imul_nn (1865992972301201833/128000000000000000) (299921154806636727/20480000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (527335/262144) (544793/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (1047/512) (8729/262144) (by norm_num) hx3
  have hc3r : (-4861860413/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-853364203/2000000000) := cos_encl2 _ (1047/512) (isub (-4861860413/10000000000) (-853364203/2000000000) (imul_py (-4565606289/10000000000) (-4563075139/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-74063531/2500000000) (74063531/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2184990701/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9048950827/10000000000) := sin_encl2 _ (1047/512) (iadd (2184990701/2500000000) (9048950827/10000000000) (imul_nn (8891990611/10000000000) (444846151/500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-152027807/10000000000) (152027807/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4861860413/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-853364203/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2184990701/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9048950827/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-327590977/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-13889723/62500000) := imul_px (-327590977/1250000000) (-13889723/62500000) hp3 hc3 (by norm_num)
  have hi3 : (4552172663/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2438864459/5000000000) := imul_nn (4552172663/10000000000) (2438864459/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (361068401/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (264302863/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1154271119/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (400139251/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2354620972360550163/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (18922918029298647/1024000000000000) := imul_nn (2354620972360550163/128000000000000000) (18922918029298647/1024000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3056129/524288) (3100159/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1503/256) (22015/524288) (by norm_num) hx4
  have hc4r : (8986590867/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9331033301/10000000000) := cos_encl2 _ (1503/256) (isub (8986590867/10000000000) (9331033301/10000000000) (imul_nn (572173321/625000000) (1145356379/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-168182269/10000000000) (168182269/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-548752167/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5651539/15625000) := sin_encl2 _ (1503/256) (iadd (-548752167/1250000000) (-5651539/15625000) (imul_py (-2002633327/5000000000) (-2000867821/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-192375341/5000000000) (192375341/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8986590867/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9331033301/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-548752167/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-5651539/15625000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3945678587/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4278299049/10000000000) := imul_nn (3945678587/10000000000) (4278299049/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-201283249/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1588083881/10000000000) := imul_px (-201283249/1000000000) (-1588083881/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4667815389/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1399953341/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (751704621/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (962828827/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5467260588535468299/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (43937655009475227/2048000000000000) := imul_nn (5467260588535468299/256000000000000000) (43937655009475227/2048000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2628705/1048576) (2730911/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2617/1024) (51103/1048576) (by norm_num) hx5
  have hc5r : (-8601484561/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8052599713/10000000000) := cos_encl2 _ (2617/1024) (isub (-8601484561/10000000000) (-8052599713/10000000000) (imul_py (-8331989591/10000000000) (-8322094683/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-26949497/1000000000) (26949497/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (5117101547/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187159577/2000000000) := sin_encl2 _ (2617/1024) (iadd (5117101547/10000000000) (1187159577/2000000000) (imul_nn (2761583107/5000000000) (2764866609/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-406064667/10000000000) (406064667/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8601484561/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8052599713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (5117101547/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1187159577/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3478587421/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3096866527/10000000000) := imul_px (-3478587421/10000000000) (-3096866527/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (196793347/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2400538153/10000000000) := imul_nn (196793347/1000000000) (2400538153/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (18581687/156250000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2502946837/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (229058263/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (450917643/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (6086606916964530037/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (97830067019900397/4096000000000000) := imul_nn (6086606916964530037/256000000000000000) (97830067019900397/4096000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2582745/524288) (2639655/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1275/256) (28455/524288) (by norm_num) hx6
  have hc6r : (106077571/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (317215307/1000000000) := cos_encl2 _ (1275/256) (isub (106077571/500000000) (317215307/1000000000) (imul_nn (52898033/200000000) (66220071/250000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-52335023/1000000000) (52335023/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9786573131/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4742425459/5000000000) := sin_encl2 _ (1275/256) (iadd (-9786573131/10000000000) (-4742425459/5000000000) (imul_py (-9642813051/10000000000) (-4814305499/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-1797001/125000000) (1797001/125000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (106077571/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (317215307/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9786573131/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4742425459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (732193899/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1157828527/10000000000) := imul_nn (732193899/10000000000) (1157828527/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3572076537/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-81835749/250000000) := imul_px (-3572076537/10000000000) (-81835749/250000000) hp6 hs6 (by norm_num)
  have hS6 : (1921421867/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (915193841/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1077190019/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (492656541/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (6610256776337725463/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (132808367673085923/5120000000000000) := imul_nn (6610256776337725463/256000000000000000) (132808367673085923/5120000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (722019/1048576) (845725/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1531/2048) (61853/1048576) (by norm_num) hx7
  have hc7r : (6919722279/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7734535981/10000000000) := cos_encl2 _ (1531/2048) (isub (6919722279/10000000000) (7734535981/10000000000) (imul_nn (3660374911/5000000000) (3666754219/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-401027543/10000000000) (401027543/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (794261223/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7231089997/10000000000) := sin_encl2 _ (1531/2048) (iadd (794261223/1250000000) (7231089997/10000000000) (imul_nn (271467039/400000000) (3399251903/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-432586191/10000000000) (432586191/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (6919722279/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (7734535981/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (794261223/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7231089997/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (2179272419/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (129430563/500000000) := imul_nn (2179272419/10000000000) (129430563/500000000) hp7 hc7 (by norm_num)
  have hi7 : (1000567079/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2420116867/10000000000) := imul_nn (1000567079/5000000000) (2420116867/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2050347143/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (48823333/78125000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1038878549/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1272273839/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (7063862917083226697/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (567687540878838471/20480000000000000) := imul_nn (7063862917083226697/256000000000000000) (567687540878838471/20480000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1289995/524288) (1356021/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (323/128) (33013/524288) (by norm_num) hx8
  have hc8r : (-8514406009/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1553683589/2000000000) := cos_encl2 _ (323/128) (isub (-8514406009/10000000000) (-1553683589/2000000000) (imul_py (-8149489917/10000000000) (-8133334037/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-91229023/2500000000) (91229023/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (5270686647/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6308478299/10000000000) := sin_encl2 _ (323/128) (iadd (5270686647/10000000000) (6308478299/10000000000) (imul_nn (5783838027/10000000000) (5795326919/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-25657569/500000000) (25657569/500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8514406009/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1553683589/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (5270686647/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6308478299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-330427729/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1130036979/5000000000) := imul_px (-330427729/1250000000) (-1130036979/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1533406379/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (979279661/5000000000) := imul_nn (1533406379/10000000000) (979279661/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (728636227/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1994656333/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (227556823/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (8319928517/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1865992972301989937/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (599842309613031303/20480000000000000) := imul_nn (1865992972301989937/64000000000000000) (599842309613031303/20480000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4218681/1048576) (4358343/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1047/256) (69831/1048576) (by norm_num) hx9
  have hc9r : (-3186035987/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2638546637/5000000000) := cos_encl2 _ (1047/256) (isub (-3186035987/5000000000) (-2638546637/5000000000) (imul_py (-1166209569/2000000000) (-5818117403/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-541024129/10000000000) (541024129/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4256147091/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7717629861/10000000000) := sin_encl2 _ (1047/256) (iadd (-4256147091/5000000000) (-7717629861/10000000000) (imul_py (-8123969537/10000000000) (-4052977253/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-77664929/2000000000) (77664929/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-3186035987/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2638546637/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4256147091/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7717629861/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-462870453/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-715785693/5000000000) := imul_px (-462870453/2500000000) (-715785693/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1236674501/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-261705107/1250000000) := imul_px (-1236674501/5000000000) (-261705107/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (-197104679/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (15985883/62500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3215571573/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6226287661/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_nx (-111901181/1000000000) (34493319/2000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (21334563737/5000000000) (1659938019/200000000) hT hI9 (by norm_num)
  have e3 := icmul (-4165834077/2500000000) (-6442071237/5000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (6221694839/2500000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (70285225071/10000000000) := iadd (6221694839/2500000000) (70285225071/10000000000) (iadd (2596882229/625000000) (16633873509/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-262742077/500000000) (17047445543/5000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-681000213/2500000000) (-1306325951/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-11130070509/5000000000) (-2355345963/1250000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (2978850423/2000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (14769758239/2500000000) := isub (2978850423/2000000000) (14769758239/2500000000) (isub (-3948515589/10000000000) (18409445969/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (4652607/80000000) (810023293/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-8242483857/2500000000) (-6945408191/2500000000) hT hi9 (by norm_num)
  have hY := iadd (-32388359553/10000000000) (-26971609471/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-24680397201/10000000000) (-18996281243/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (850541597/10000000000) (1082090189/10000000000) hM hi9 (by norm_num)
  have hYI := isub (-2576248739/1000000000) (-496170571/250000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1779507484437/10000000000) (-1763089752197/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8293457031/5000000000) (4998779297/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (252398884019/10000000000) (10296017943/312500000) hw hr9 (by norm_num)
  have g2 := imul_px (-6181862893/10000000000) (-694540819/2000000000) hwi hi9 (by norm_num)
  have hZ := iadd (123108510563/5000000000) (325999870081/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1156893619/2500000000) (-474907031/2000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (369127673799/10000000000) (440134306069/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-88952376109/2000000000) (-185751104477/5000000000) g3 g4 (by norm_num)
  have hPR2 : (40652371323/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (22374480541/2500000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10349748987/5000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (68520441383/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (40652371323/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10349748987/5000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (9/16) (19/32) (6825/512) (4874821/16777216) (40652371323/10000000000) (10349748987/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3397/256) ≤ t) (h4 : t ≤ (6825/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3397/256) ≤ t ∧ t ≤ (6825/512) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2r : (1177310486179485279/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (94614590146553841/10240000000000000) := imul_nn (1177310486179485279/128000000000000000) (94614590146553841/10240000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3056129/1048576) (3100159/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1503/512) (22015/1048576) (by norm_num) hx2
  have hc2r : (-1228928723/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9743364117/10000000000) := cos_encl2 _ (1503/512) (isub (-1228928723/1250000000) (-9743364117/10000000000) (imul_py (-9788475631/10000000000) (-978631827/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-42954153/10000000000) (42954153/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1839947961/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (2251419713/10000000000) := sin_encl2 _ (1503/512) (iadd (1839947961/10000000000) (2251419713/10000000000) (imul_nn (2045458379/10000000000) (409181859/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-102755209/5000000000) (102755209/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1228928723/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9743364117/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1839947961/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2251419713/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6514486847/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1579447111/2500000000) := imul_px (-6514486847/10000000000) (-1579447111/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (238611671/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (74591613/500000000) := imul_nn (238611671/2000000000) (74591613/500000000) hp2 hs2 (by norm_num)
  have hS2 : (3485513153/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (920552889/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (238611671/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (74591613/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3r : (1865992972301201833/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (299921154806636727/20480000000000000) := imul_nn (1865992972301201833/128000000000000000) (299921154806636727/20480000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (527335/262144) (544793/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (1047/512) (8729/262144) (by norm_num) hx3
  have hc3r : (-4861860413/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-853364203/2000000000) := cos_encl2 _ (1047/512) (isub (-4861860413/10000000000) (-853364203/2000000000) (imul_py (-4565606289/10000000000) (-4563075139/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-74063531/2500000000) (74063531/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2184990701/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9048950827/10000000000) := sin_encl2 _ (1047/512) (iadd (2184990701/2500000000) (9048950827/10000000000) (imul_nn (8891990611/10000000000) (444846151/500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-152027807/10000000000) (152027807/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4861860413/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-853364203/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2184990701/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9048950827/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-633070221/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2147353221/10000000000) := imul_px (-633070221/2500000000) (-2147353221/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2199270513/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2356555233/5000000000) := imul_nn (2199270513/5000000000) (2356555233/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (953232269/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (306971667/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5591599381/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3102471363/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4r : (2354620972360550163/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (18922918029298647/1024000000000000) := imul_nn (2354620972360550163/128000000000000000) (18922918029298647/1024000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3056129/524288) (3100159/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1503/256) (22015/524288) (by norm_num) hx4
  have hc4r : (8986590867/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9331033301/10000000000) := cos_encl2 _ (1503/256) (isub (8986590867/10000000000) (9331033301/10000000000) (imul_nn (572173321/625000000) (1145356379/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-168182269/10000000000) (168182269/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-548752167/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5651539/15625000) := sin_encl2 _ (1503/256) (iadd (-548752167/1250000000) (-5651539/15625000) (imul_py (-2002633327/5000000000) (-2000867821/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-192375341/5000000000) (192375341/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8986590867/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9331033301/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-548752167/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-5651539/15625000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3778394739/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4096913261/10000000000) := imul_nn (3778394739/10000000000) (4096913261/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-963747511/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-760377163/5000000000) := imul_px (-963747511/5000000000) (-760377163/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (9241459/19531250) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1407942899/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3664104359/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (11710471/25000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5r : (5467260588535468299/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (43937655009475227/2048000000000000) := imul_nn (5467260588535468299/256000000000000000) (43937655009475227/2048000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2628705/1048576) (2730911/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2617/1024) (51103/1048576) (by norm_num) hx5
  have hc5r : (-8601484561/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8052599713/10000000000) := cos_encl2 _ (2617/1024) (isub (-8601484561/10000000000) (-8052599713/10000000000) (imul_py (-8331989591/10000000000) (-8322094683/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-26949497/1000000000) (26949497/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (5117101547/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187159577/2000000000) := sin_encl2 _ (2617/1024) (iadd (5117101547/10000000000) (1187159577/2000000000) (imul_nn (2761583107/5000000000) (2764866609/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-406064667/10000000000) (406064667/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8601484561/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8052599713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (5117101547/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1187159577/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-103373721/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2944961999/10000000000) := imul_px (-103373721/312500000) (-2944961999/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (467851071/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2282789247/10000000000) := imul_nn (467851071/2500000000) (2282789247/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (44489623/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2686809597/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5535508643/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (6966977647/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp32 rp33 h1 h2
  have hx6r : (6086606916964530037/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (97830067019900397/4096000000000000) := imul_nn (6086606916964530037/256000000000000000) (97830067019900397/4096000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2582745/524288) (2639655/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1275/256) (28455/524288) (by norm_num) hx6
  have hc6r : (106077571/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (317215307/1000000000) := cos_encl2 _ (1275/256) (isub (106077571/500000000) (317215307/1000000000) (imul_nn (52898033/200000000) (66220071/250000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-52335023/1000000000) (52335023/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9786573131/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4742425459/5000000000) := sin_encl2 _ (1275/256) (iadd (-9786573131/10000000000) (-4742425459/5000000000) (imul_py (-9642813051/10000000000) (-4814305499/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-1797001/125000000) (1797001/125000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (106077571/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (317215307/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9786573131/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4742425459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (138464621/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (136847563/1250000000) := imul_nn (138464621/2000000000) (136847563/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-3377563827/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-154758951/500000000) := imul_px (-3377563827/10000000000) (-154758951/500000000) hp6 hs6 (by norm_num)
  have hS6 : (2115991041/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3781590101/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (134871551/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3871798627/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp34 rp35 h1 h2
  have hx7r : (6610256776337725463/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (132808367673085923/5120000000000000) := imul_nn (6610256776337725463/256000000000000000) (132808367673085923/5120000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (722019/1048576) (845725/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1531/2048) (61853/1048576) (by norm_num) hx7
  have hc7r : (6919722279/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7734535981/10000000000) := cos_encl2 _ (1531/2048) (isub (6919722279/10000000000) (7734535981/10000000000) (imul_nn (3660374911/5000000000) (3666754219/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-401027543/10000000000) (401027543/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (794261223/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7231089997/10000000000) := sin_encl2 _ (1531/2048) (iadd (794261223/1250000000) (7231089997/10000000000) (imul_nn (271467039/400000000) (3399251903/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-432586191/10000000000) (432586191/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (6919722279/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (7734535981/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (794261223/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7231089997/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (2050700133/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2435889219/10000000000) := imul_nn (2050700133/10000000000) (2435889219/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1883071637/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2277335603/10000000000) := imul_nn (1883071637/10000000000) (2277335603/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2083345587/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (155436983/250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4041016453/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (614913423/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp36 rp37 h1 h2
  have hx8r : (7063862917083226697/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (567687540878838471/20480000000000000) := imul_nn (7063862917083226697/256000000000000000) (567687540878838471/20480000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1289995/524288) (1356021/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (323/128) (33013/524288) (by norm_num) hx8
  have hc8r : (-8514406009/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1553683589/2000000000) := cos_encl2 _ (323/128) (isub (-8514406009/10000000000) (-1553683589/2000000000) (imul_py (-8149489917/10000000000) (-8133334037/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-91229023/2500000000) (91229023/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (5270686647/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6308478299/10000000000) := sin_encl2 _ (323/128) (iadd (5270686647/10000000000) (6308478299/10000000000) (imul_nn (5783838027/10000000000) (5795326919/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-25657569/500000000) (25657569/500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8514406009/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1553683589/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (5270686647/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6308478299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-19352403/78125000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-529469649/2500000000) := imul_px (-19352403/78125000) (-529469649/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (1436930211/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1835334071/10000000000) := imul_nn (1436930211/10000000000) (1835334071/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (168958359/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1024900181/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (684743333/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7984468301/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-333092559/2000000000) (-316796923/5000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (72689784443/10000000000) (106433586239/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-19352403/9765625) (-529469649/312500000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (3200466311/625000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (710855709/80000000) := iadd (3200466311/625000000) (710855709/80000000) (iadd (4439020103/625000000) (105799992393/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11209991123/5000000000) (54647997933/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-405461281/1250000000) (-2054229999/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (1436930211/1250000000) (1835334071/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (9791539677/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (46396246493/10000000000) := isub (9791539677/10000000000) (46396246493/10000000000) (isub (4894842449/2000000000) (57891688181/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (794204473/10000000000) (251581239/2500000000) hM hr8 (by norm_num)
  have u2 := imul_nn (9533695169/5000000000) (3058143319/1250000000) hT hi8 (by norm_num)
  have hY := iadd (19861594811/10000000000) (6367867877/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-33020037619/10000000000) (-28103256213/10000000000) hT hr8 (by norm_num)
  have v2 := imul_py (-745604467/10000000000) (-538848829/10000000000) hM hi8 (by norm_num)
  have hYI := isub (-3248118879/1000000000) (-13678825873/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1779448890687/10000000000) (-1763031158447/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (24880371093/10000000000) (33325195313/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (74677719091/2000000000) (440788634247/10000000000) hw hr8 (by norm_num)
  have g2 := imul_nn (446891961/1250000000) (6116286639/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (376963731143/10000000000) (223452460443/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1651001881/2000000000) (-5269360539/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-326588317669/10000000000) (-5066705469/200000000) hw hi8 (by norm_num)
  have hZI := isub (49016052809/2000000000) (32131895713/1000000000) g3 g4 (by norm_num)
  have hPR2 : (21199215377/5000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (83581425813/10000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (26023284967/10000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (65983913359/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (21199215377/5000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (26023284967/10000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (19/32) (5/8) (6825/512) (2440509/8388608) (21199215377/5000000000) (26023284967/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (6825/512) ≤ t) (h4 : t ≤ (857/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6825/512) ≤ t ∧ t ≤ (857/64) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (94614590146305411/10240000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (297013566870317369/32000000000000000) := imul_nn (94614590146305411/10240000000000000) (297013566870317369/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3100135/1048576) (3144217/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3049/1024) (22041/1048576) (by norm_num) hx2
  have hc2r : (-4950031561/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-491461231/500000000) := cos_encl2 _ (3049/1024) (isub (-4950031561/5000000000) (-491461231/500000000) (imul_py (-1973146727/2000000000) (-9863554107/10000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-34329487/10000000000) (34329487/10000000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (89090571/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1840564111/10000000000) := sin_encl2 _ (3049/1024) (iadd (89090571/625000000) (1840564111/10000000000) (imul_nn (816413111/5000000000) (65327481/400000000) pt38.2 hd2.1 (by norm_num)) (imul_nx (-103688543/5000000000) (103688543/5000000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4950031561/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-491461231/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (89090571/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1840564111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-670360893/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3256511367/5000000000) := imul_px (-670360893/1000000000) (-3256511367/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (236132121/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (311574327/2500000000) := imul_nn (236132121/2500000000) (311574327/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (329639107/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1743488633/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (236132121/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (311574327/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (149960577403069797/10240000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (941510731389332143/64000000000000000) := imul_nn (149960577403069797/10240000000000000) (941510731389332143/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (272357/131072) (281115/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1081/512) (4379/131072) (by norm_num) hx3
  have hc3r : (-2716190997/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214146771/2500000000) := cos_encl2 _ (1081/512) (isub (-2716190997/5000000000) (-1214146771/2500000000) (imul_py (-5145920469/10000000000) (-5143048609/10000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-11458461/400000000) (11458461/400000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (524852847/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8746272103/10000000000) := sin_encl2 _ (1081/512) (iadd (524852847/625000000) (8746272103/10000000000) (imul_nn (428478311/500000000) (1714870287/2000000000) pt39.2 hd3.1 (by norm_num)) (imul_nx (-42980167/2500000000) (42980167/2500000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2716190997/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1214146771/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (524852847/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8746272103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2928260663/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2529532843/10000000000) := imul_px (-2928260663/10000000000) (-2529532843/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (437387817/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (942914713/2000000000) := imul_nn (437387817/1000000000) (942914713/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (368130407/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (957444423/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2659203327/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5960870873/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (189229180292737767/10240000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (59402713374025423/3200000000000000) := imul_nn (189229180292737767/10240000000000000) (59402713374025423/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6200271/1048576) (6288433/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3049/512) (44081/1048576) (by norm_num) hx4
  have hc4r : (1864540781/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9602011183/10000000000) := cos_encl2 _ (3049/512) (isub (1864540781/2000000000) (9602011183/10000000000) (imul_nn (9458175059/10000000000) (9466540029/10000000000) pt40.1 hd4.1 (by norm_num)) (imul_nx (-67735577/5000000000) (67735577/5000000000) pt40.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-452560091/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705426751/2500000000) := sin_encl2 _ (3049/512) (iadd (-452560091/1250000000) (-705426751/2500000000) (imul_py (-25175919/78125000) (-32196701/100000000) pt40.2 hd4.1 (by norm_num)) (imul_px (-49745387/1250000000) (49745387/1250000000) pt40.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1864540781/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9602011183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-452560091/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-705426751/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (81865067/200000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4402542997/10000000000) := imul_nn (81865067/200000000) (4402542997/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1659998283/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1238906841/10000000000) := imul_px (-1659998283/10000000000) (-1238906841/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4461383757/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (267999371/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3658408371/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4611293/9765625) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (439376550094254591/20480000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (137928829095678643/6400000000000000) := imul_nn (439376550094254591/20480000000000000) (137928829095678643/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2730885/1048576) (2833531/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2717/1024) (51323/1048576) (by norm_num) hx5
  have hc5r : (-9061049623/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8591264277/10000000000) := cos_encl2 _ (2717/1024) (isub (-9061049623/10000000000) (-8591264277/10000000000) (imul_py (-353257849/400000000) (-352834707/400000000) pt41.1 hd5.1 (by norm_num)) (imul_px (-114801699/5000000000) (114801699/5000000000) pt41.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (2126565119/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (512326707/1000000000) := sin_encl2 _ (2717/1024) (iadd (2126565119/5000000000) (512326707/1000000000) (imul_nn (585673643/1250000000) (1172752041/2500000000) pt41.2 hd5.1 (by norm_num)) (imul_nx (-216129453/5000000000) (216129453/5000000000) pt41.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9061049623/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8591264277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (2126565119/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (512326707/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-366444339/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3304025993/10000000000) := imul_px (-366444339/1000000000) (-3304025993/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (408916907/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2071936799/10000000000) := imul_nn (408916907/2500000000) (2071936799/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (796940367/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2055961427/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5294075999/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (6793900831/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (489150335099004033/20480000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (307107573025841173/12800000000000000) := imul_nn (489150335099004033/20480000000000000) (307107573025841173/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5279063/1048576) (5393065/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5211/1024) (57001/1048576) (by norm_num) hx6
  have hc6r : (3165511329/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4182008811/10000000000) := cos_encl2 _ (5211/1024) (isub (3165511329/10000000000) (4182008811/10000000000) (imul_nn (146841761/400000000) (735295223/2000000000) pt42.1 hd6.1 (by norm_num)) (imul_nx (-63191587/1250000000) (63191587/1250000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-296859577/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1817211327/2000000000) := sin_encl2 _ (5211/1024) (iadd (-296859577/312500000) (-1817211327/2000000000) (imul_py (-9299651789/10000000000) (-928591131/1000000000) pt42.2 hd6.1 (by norm_num)) (imul_px (-7994187/400000000) (7994187/400000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3165511329/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4182008811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-296859577/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1817211327/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1092487347/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (305284707/2000000000) := imul_nn (1092487347/10000000000) (305284707/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-866824467/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-48996833/156250000) := imul_px (-866824467/2500000000) (-48996833/156250000) hp6 hs6 (by norm_num)
  have hS6 : (944713857/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1791192481/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1826778131/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3658103519/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (531233470691845467/20480000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (416911249435291707/16000000000000000) := imul_nn (531233470691845467/20480000000000000) (416911249435291707/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (105677/131072) (121139/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (443/512) (7731/131072) (by norm_num) hx7
  have hc7r : (6024331917/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (693362249/1000000000) := cos_encl2 _ (443/512) (isub (6024331917/10000000000) (693362249/1000000000) (imul_nn (1294667449/2000000000) (3242308581/5000000000) pt43.1 hd7.1 (by norm_num)) (imul_px (-28062833/625000000) (28062833/625000000) pt43.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (3608374837/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3997476937/5000000000) := sin_encl2 _ (443/512) (iadd (3608374837/5000000000) (3997476937/5000000000) (imul_nn (759923087/1000000000) (3806236339/5000000000) pt43.2 hd7.1 (by norm_num)) (imul_px (-95620299/2500000000) (95620299/2500000000) pt43.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (6024331917/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (693362249/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (3608374837/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3997476937/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1897281403/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1160279899/5000000000) := imul_nn (1897281403/10000000000) (1160279899/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1136408579/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (535153697/2000000000) := imul_nn (1136408579/5000000000) (535153697/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (3786709117/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (147573619/250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4099595289/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1583468001/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (567687540878339973/20480000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1782081401220383039/64000000000000000) := imul_nn (567687540878339973/20480000000000000) (1782081401220383039/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2712009/1048576) (2844215/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2713/1024) (66103/1048576) (by norm_num) hx8
  have hc8r : (-142358621/156250000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-265551419/312500000) := cos_encl2 _ (2713/1024) (isub (-142358621/156250000) (-265551419/312500000) (imul_py (-4406527321/5000000000) (-879554251/1000000000) pt44.1 hd8.1 (by norm_num)) (imul_px (-148948551/5000000000) (148948551/5000000000) pt44.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1040124717/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5281051551/10000000000) := sin_encl2 _ (2713/1024) (iadd (1040124717/2500000000) (5281051551/10000000000) (imul_nn (589510037/1250000000) (4725470123/10000000000) pt44.2 hd8.1 (by norm_num)) (imul_nx (-138895357/2500000000) (138895357/2500000000) pt44.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-142358621/156250000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-265551419/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1040124717/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (5281051551/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2828628177/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2472228867/10000000000) := imul_px (-2828628177/10000000000) (-2472228867/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1210418287/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1639579667/10000000000) := imul_nn (1210418287/10000000000) (1639579667/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (47904047/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3430715893/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (663751697/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7973451671/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (149960577403133133/5120000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1883021462777904127/64000000000000000) := imul_nn (149960577403133133/5120000000000000) (1883021462777904127/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2179167/524288) (2249121/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (8649/2048) (34977/524288) (by norm_num) hx9
  have hc9r : (-2644230889/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4100262191/10000000000) := cos_encl2 _ (8649/2048) (isub (-2644230889/5000000000) (-4100262191/10000000000) (imul_py (-2349795533/5000000000) (-4689132903/10000000000) pt45.1 hd9.1 (by norm_num)) (imul_nx (-73608839/1250000000) (73608839/1250000000) pt45.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9140407271/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1061714217/1250000000) := sin_encl2 _ (8649/2048) (iadd (-9140407271/10000000000) (-1061714217/1250000000) (imul_py (-4413440943/5000000000) (-8807239121/10000000000) pt45.2 hd9.1 (by norm_num)) (imul_nx (-62705077/2000000000) (62705077/2000000000) pt45.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2644230889/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4100262191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9140407271/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1061714217/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-768312947/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-111232031/1000000000) := imul_px (-768312947/5000000000) (-111232031/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2655854781/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1152088557/5000000000) := imul_px (-2655854781/10000000000) (-1152088557/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-289272477/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2318395583/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (530831759/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (5669274557/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp47 rp48 h1 h2
  have hx10r : (62860573038711903/2048000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (986657712348330933/32000000000000000) := imul_nn (62860573038711903/2048000000000000) (986657712348330933/32000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (5830527/1048576) (5977217/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (11531/2048) (73345/1048576) (by norm_num) hx10
  have hc10r : (7499465733/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2092162959/2500000000) := cos_encl2 _ (11531/2048) (isub (7499465733/10000000000) (2092162959/2500000000) (imul_nn (3962171161/5000000000) (7943775247/10000000000) pt46.1 hd10.1 (by norm_num)) (imul_nx (-424876589/10000000000) (424876589/10000000000) pt46.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-6629888737/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5503738911/10000000000) := sin_encl2 _ (11531/2048) (iadd (-6629888737/10000000000) (-5503738911/10000000000) (imul_py (-6074243561/10000000000) (-6059384087/10000000000) pt46.2 hd10.1 (by norm_num)) (imul_px (-69455647/1250000000) (69455647/1250000000) pt46.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7499465733/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2092162959/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-6629888737/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-5503738911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1911085297/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2291689163/10000000000) := imul_nn (1911085297/10000000000) (2291689163/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1815542631/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-1402515177/10000000000) := imul_px (-1815542631/10000000000) (-1402515177/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1332540343/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2305042373/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (209654041/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (213337969/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-2016912077/10000000000) (-270672257/5000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (11178818983/10000000000) (57134574823/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (1911085297/1000000000) (2291689163/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (7068189969/2500000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (79510121939/10000000000) := iadd (7068189969/2500000000) (79510121939/10000000000) (iadd (4580953453/5000000000) (56593230309/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4440716719/2500000000) (15432979013/2500000000) hT hS10 (by norm_num)
  have f2 := imul_py (-1866707229/10000000000) (-42585977/1250000000) hM hI10 (by norm_num)
  have f3 := icmul (-1815542631/1000000000) (-1402515177/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (16064353231/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (81754049591/10000000000) := isub (16064353231/5000000000) (81754049591/10000000000) (isub (4525888673/2500000000) (63598623281/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1002614009/10000000000) (-776378401/10000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-1519453159/625000000) (-233695461/125000000) hT hi10 (by norm_num)
  have hY := iadd (-25313864553/10000000000) (-19472015281/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3184364539/1250000000) (30687150199/10000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (56977179/1000000000) (397149951/5000000000) hM hi10 (by norm_num)
  have hYI := isub (2468061641/1000000000) (30117378409/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1795686035157/10000000000) (-444798746109/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (2082824707/1250000000) (2571/1024) hT h2s (by norm_num)
  have g1 := imul_py (-102878855673/2500000000) (-13600773501/400000000) hw hr10 (by norm_num)
  have g2 := imul_px (-4558359477/10000000000) (-233695461/1000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-416073782169/10000000000) (-68471258427/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3184364539/10000000000) (5753840663/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (249534796851/10000000000) (40751806859/1250000000) hw hi10 (by norm_num)
  have hZI := isub (-322830090333/10000000000) (-60945239047/2500000000) g3 g4 (by norm_num)
  have hPR2 : (34541485997/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (17862817023/2000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1797470813/1250000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (33691116709/5000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (34541485997/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1797470813/1250000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (9/16) (19/32) (857/64) (1148577/4194304) (34541485997/10000000000) (1797470813/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (6825/512) ≤ t) (h4 : t ≤ (857/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6825/512) ≤ t ∧ t ≤ (857/64) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2r : (94614590146305411/10240000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (297013566870317369/32000000000000000) := imul_nn (94614590146305411/10240000000000000) (297013566870317369/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3100135/1048576) (3144217/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3049/1024) (22041/1048576) (by norm_num) hx2
  have hc2r : (-4950031561/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-491461231/500000000) := cos_encl2 _ (3049/1024) (isub (-4950031561/5000000000) (-491461231/500000000) (imul_py (-1973146727/2000000000) (-9863554107/10000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-34329487/10000000000) (34329487/10000000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (89090571/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1840564111/10000000000) := sin_encl2 _ (3049/1024) (iadd (89090571/625000000) (1840564111/10000000000) (imul_nn (816413111/5000000000) (65327481/400000000) pt38.2 hd2.1 (by norm_num)) (imul_nx (-103688543/5000000000) (103688543/5000000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4950031561/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-491461231/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (89090571/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1840564111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6559964563/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6373462079/10000000000) := imul_px (-6559964563/10000000000) (-6373462079/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (184857837/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (609795877/5000000000) := imul_nn (184857837/2000000000) (609795877/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3440035437/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3626537921/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (184857837/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (609795877/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3r : (149960577403069797/10240000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (941510731389332143/64000000000000000) := imul_nn (149960577403069797/10240000000000000) (941510731389332143/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (272357/131072) (281115/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1081/512) (4379/131072) (by norm_num) hx3
  have hc3r : (-2716190997/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214146771/2500000000) := cos_encl2 _ (1081/512) (isub (-2716190997/5000000000) (-1214146771/2500000000) (imul_py (-5145920469/10000000000) (-5143048609/10000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-11458461/400000000) (11458461/400000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (524852847/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8746272103/10000000000) := sin_encl2 _ (1081/512) (iadd (524852847/625000000) (8746272103/10000000000) (imul_nn (428478311/500000000) (1714870287/2000000000) pt39.2 hd3.1 (by norm_num)) (imul_nx (-42980167/2500000000) (42980167/2500000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2716190997/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1214146771/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (524852847/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8746272103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2829434807/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1222081719/5000000000) := imul_px (-2829434807/10000000000) (-1222081719/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (16508843/39062500) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4555461443/10000000000) := imul_nn (16508843/39062500) (4555461443/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (61060063/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1182374483/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5150552993/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5775053197/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4r : (189229180292737767/10240000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (59402713374025423/3200000000000000) := imul_nn (189229180292737767/10240000000000000) (59402713374025423/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6200271/1048576) (6288433/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3049/512) (44081/1048576) (by norm_num) hx4
  have hc4r : (1864540781/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9602011183/10000000000) := cos_encl2 _ (3049/512) (isub (1864540781/2000000000) (9602011183/10000000000) (imul_nn (9458175059/10000000000) (9466540029/10000000000) pt40.1 hd4.1 (by norm_num)) (imul_nx (-67735577/5000000000) (67735577/5000000000) pt40.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-452560091/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705426751/2500000000) := sin_encl2 _ (3049/512) (iadd (-452560091/1250000000) (-705426751/2500000000) (imul_py (-25175919/78125000) (-32196701/100000000) pt40.2 hd4.1 (by norm_num)) (imul_px (-49745387/1250000000) (49745387/1250000000) pt40.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1864540781/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9602011183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-452560091/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-705426751/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (783942563/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2107944837/5000000000) := imul_nn (783942563/2000000000) (2107944837/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1589619823/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1186381249/10000000000) := imul_px (-1589619823/10000000000) (-1186381249/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (906062689/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5398264157/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (356093317/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1147167987/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5r : (439376550094254591/20480000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (137928829095678643/6400000000000000) := imul_nn (439376550094254591/20480000000000000) (137928829095678643/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2730885/1048576) (2833531/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2717/1024) (51323/1048576) (by norm_num) hx5
  have hc5r : (-9061049623/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8591264277/10000000000) := cos_encl2 _ (2717/1024) (isub (-9061049623/10000000000) (-8591264277/10000000000) (imul_py (-353257849/400000000) (-352834707/400000000) pt41.1 hd5.1 (by norm_num)) (imul_px (-114801699/5000000000) (114801699/5000000000) pt41.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (2126565119/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (512326707/1000000000) := sin_encl2 _ (2717/1024) (iadd (2126565119/5000000000) (512326707/1000000000) (imul_nn (585673643/1250000000) (1172752041/2500000000) pt41.2 hd5.1 (by norm_num)) (imul_nx (-216129453/5000000000) (216129453/5000000000) pt41.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9061049623/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8591264277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (2126565119/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (512326707/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3484698611/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1570980039/5000000000) := imul_px (-3484698611/10000000000) (-1570980039/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1555436427/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1970306133/10000000000) := imul_nn (1555436427/10000000000) (1970306133/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (522807417/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2256304079/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5116369597/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (6558978081/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp32 rp33 h1 h2
  have hx6r : (489150335099004033/20480000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (307107573025841173/12800000000000000) := imul_nn (489150335099004033/20480000000000000) (307107573025841173/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5279063/1048576) (5393065/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5211/1024) (57001/1048576) (by norm_num) hx6
  have hc6r : (3165511329/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4182008811/10000000000) := cos_encl2 _ (5211/1024) (isub (3165511329/10000000000) (4182008811/10000000000) (imul_nn (146841761/400000000) (735295223/2000000000) pt42.1 hd6.1 (by norm_num)) (imul_nx (-63191587/1250000000) (63191587/1250000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-296859577/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1817211327/2000000000) := sin_encl2 _ (5211/1024) (iadd (-296859577/312500000) (-1817211327/2000000000) (imul_py (-9299651789/10000000000) (-928591131/1000000000) pt42.2 hd6.1 (by norm_num)) (imul_px (-7994187/400000000) (7994187/400000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3165511329/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4182008811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-296859577/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1817211327/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (51649859/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (721652079/5000000000) := imul_nn (51649859/500000000) (721652079/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3278490743/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1482520501/5000000000) := imul_px (-3278490743/10000000000) (-1482520501/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1039306007/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3699608237/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (918939427/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3593937079/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp34 rp35 h1 h2
  have hx7r : (531233470691845467/20480000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (416911249435291707/16000000000000000) := imul_nn (531233470691845467/20480000000000000) (416911249435291707/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (105677/131072) (121139/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (443/512) (7731/131072) (by norm_num) hx7
  have hc7r : (6024331917/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (693362249/1000000000) := cos_encl2 _ (443/512) (isub (6024331917/10000000000) (693362249/1000000000) (imul_nn (1294667449/2000000000) (3242308581/5000000000) pt43.1 hd7.1 (by norm_num)) (imul_px (-28062833/625000000) (28062833/625000000) pt43.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (3608374837/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3997476937/5000000000) := sin_encl2 _ (443/512) (iadd (3608374837/5000000000) (3997476937/5000000000) (imul_nn (759923087/1000000000) (3806236339/5000000000) pt43.2 hd7.1 (by norm_num)) (imul_px (-95620299/2500000000) (95620299/2500000000) pt43.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (6024331917/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (693362249/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (3608374837/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3997476937/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1785345967/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2183652169/10000000000) := imul_nn (1785345967/10000000000) (2183652169/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2138725937/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (251790437/1000000000) := imul_nn (2138725937/10000000000) (251790437/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (3863957981/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2941630203/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3976604791/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6111841449/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp36 rp37 h1 h2
  have hx8r : (567687540878339973/20480000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1782081401220383039/64000000000000000) := imul_nn (567687540878339973/20480000000000000) (1782081401220383039/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2712009/1048576) (2844215/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2713/1024) (66103/1048576) (by norm_num) hx8
  have hc8r : (-142358621/156250000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-265551419/312500000) := cos_encl2 _ (2713/1024) (isub (-142358621/156250000) (-265551419/312500000) (imul_py (-4406527321/5000000000) (-879554251/1000000000) pt44.1 hd8.1 (by norm_num)) (imul_px (-148948551/5000000000) (148948551/5000000000) pt44.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1040124717/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5281051551/10000000000) := sin_encl2 _ (2713/1024) (iadd (1040124717/2500000000) (5281051551/10000000000) (imul_nn (589510037/1250000000) (4725470123/10000000000) pt44.2 hd8.1 (by norm_num)) (imul_nx (-138895357/2500000000) (138895357/2500000000) pt44.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-142358621/156250000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-265551419/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1040124717/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (5281051551/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2650661437/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-463337103/2000000000) := imul_px (-2650661437/10000000000) (-463337103/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (283565829/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (768211713/5000000000) := imul_nn (283565829/2500000000) (768211713/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (37915517/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3566574891/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5110868107/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (61186119/80000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp49 rp50 h1 h2
  have hx9r : (149960577403133133/5120000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1883021462777904127/64000000000000000) := imul_nn (149960577403133133/5120000000000000) (1883021462777904127/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2179167/524288) (2249121/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (8649/2048) (34977/524288) (by norm_num) hx9
  have hc9r : (-2644230889/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4100262191/10000000000) := cos_encl2 _ (8649/2048) (isub (-2644230889/5000000000) (-4100262191/10000000000) (imul_py (-2349795533/5000000000) (-4689132903/10000000000) pt45.1 hd9.1 (by norm_num)) (imul_nx (-73608839/1250000000) (73608839/1250000000) pt45.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9140407271/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1061714217/1250000000) := sin_encl2 _ (8649/2048) (iadd (-9140407271/10000000000) (-1061714217/1250000000) (imul_py (-4413440943/5000000000) (-8807239121/10000000000) pt45.2 hd9.1 (by norm_num)) (imul_nx (-62705077/2000000000) (62705077/2000000000) pt45.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2644230889/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4100262191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9140407271/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1061714217/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-717328507/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1038507987/10000000000) := imul_px (-717328507/5000000000) (-1038507987/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-309951881/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-537818629/2500000000) := imul_px (-309951881/1250000000) (-537818629/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (-22136047/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (316008363/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2631253059/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (5496990359/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_nx (-51351359/500000000) (89927691/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (35074808843/10000000000) (36804068263/5000000000) hT hI9 (by norm_num)
  have e3 := icmul (-6455956563/5000000000) (-9346571883/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (21135868537/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (32175746167/5000000000) := iadd (21135868537/10000000000) (32175746167/5000000000) (iadd (34047781663/10000000000) (73698064217/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-741038761/2500000000) (33852395887/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-1116576167/5000000000) (-986719897/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-2789566929/1250000000) (-4840367661/2500000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (17384035497/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (58402083653/10000000000) := isub (17384035497/10000000000) (58402083653/10000000000) (isub (-1977435147/10000000000) (36085548221/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (77888099/2000000000) (145707353/2500000000) hM hr9 (by norm_num)
  have u2 := imul_px (-33203595253/10000000000) (-14338328683/5000000000) hT hi9 (by norm_num)
  have hY := iadd (-16407077379/5000000000) (-14046913977/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-19210954079/10000000000) (-69216963/50000000) hT hr9 (by norm_num)
  have v2 := imul_nx (806727943/10000000000) (503671807/5000000000) hM hi9 (by norm_num)
  have hYI := isub (-20218297693/10000000000) (-14650120543/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1795627441407/10000000000) (-889568195343/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6248474121/2500000000) (857/256) hT h2s (by norm_num)
  have g1 := imul_nx (2886948987/156250000) (51522190067/2000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-4150449407/5000000000) (-672109157/1250000000) hwi hi9 (by norm_num)
  have hZ := iadd (88231918177/5000000000) (252234077079/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-120068463/250000000) (-162227257/625000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (382741077777/10000000000) (434811018/9765625) hw hi9 (by norm_num)
  have hZI := isub (-56256152619/1250000000) (-385336713889/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9204176731/2500000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (83094070427/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (20541973351/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (16235824991/2500000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9204176731/2500000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (20541973351/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (19/32) (5/8) (857/64) (4551333/16777216) (9204176731/2500000000) (20541973351/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (1683/128) ≤ t) (h4 : t ≤ (6763/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1683/128) ≤ t ∧ t ≤ (6763/512) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp52 rp53 h1 h2
  have hx2r : (583283352440410281/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2343877191066460171/256000000000000000) := imul_nn (583283352440410281/64000000000000000) (2343877191066460171/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1484017/524288) (1506063/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (365/128) (11023/524288) (by norm_num) hx2
  have hc2r : (-964247921/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4760053979/5000000000) := cos_encl2 _ (365/128) (isub (-964247921/1000000000) (-4760053979/5000000000) (imul_py (-4791176263/5000000000) (-4790117321/5000000000) pt51.1 hd2.1 (by norm_num)) (imul_px (-15031671/2500000000) (15031671/2500000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (531542599/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (3061277321/10000000000) := sin_encl2 _ (365/128) (iadd (531542599/2000000000) (3061277321/10000000000) (imul_nn (2859179121/10000000000) (571962239/2000000000) pt51.2 hd2.1 (by norm_num)) (imul_nx (-100733063/5000000000) (100733063/5000000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-964247921/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4760053979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (531542599/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3061277321/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3126187783/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-591130887/1000000000) := imul_px (-3126187783/5000000000) (-591130887/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (330050089/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (992496593/5000000000) := imul_nn (330050089/2000000000) (992496593/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1873812217/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (408869113/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (330050089/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (992496593/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp55 rp56 h1 h2
  have hx3r : (924482240913430287/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7429914908268440237/512000000000000000) := imul_nn (924482240913430287/64000000000000000) (7429914908268440237/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (7695/4096) (7969/4096) hx3r (by norm_num)
  have hd3 := dtrig _ (979/512) (137/4096) (by norm_num) hx3
  have hc3r : (-57225403/156250000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4848313/16000000) := cos_encl2 _ (979/512) (isub (-57225403/156250000) (-4848313/16000000) (imul_py (-3347246867/10000000000) (-66907491/200000000) pt54.1 hd3.1 (by norm_num)) (imul_px (-12607157/400000000) (12607157/400000000) pt54.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (930593249/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (476755797/500000000) := sin_encl2 _ (979/512) (iadd (930593249/1000000000) (476755797/500000000) (imul_nn (4708944373/5000000000) (2355789921/2500000000) pt54.2 hd3.1 (by norm_num)) (imul_nx (-3498633/312500000) (3498633/312500000) pt54.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-57225403/156250000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4848313/16000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (930593249/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (476755797/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1843181717/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-711901133/5000000000) := imul_px (-1843181717/10000000000) (-711901133/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (546573943/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2399359381/5000000000) := imul_nn (546573943/1250000000) (2399359381/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1904442717/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (83277777/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6022841989/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1695927987/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp58 rp59 h1 h2
  have hx4r : (1166566704881603157/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (468775438212991757/25600000000000000) := imul_nn (1166566704881603157/64000000000000000) (468775438212991757/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5936069/1048576) (6024251/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (365/64) (44091/1048576) (by norm_num) hx4
  have hc4r : (8126444839/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8594752793/10000000000) := cos_encl2 _ (365/64) (isub (8126444839/10000000000) (8594752793/10000000000) (imul_nn (1671380329/2000000000) (8364295987/10000000000) pt57.1 hd4.1 (by norm_num)) (imul_nx (-115228403/5000000000) (115228403/5000000000) pt57.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-5832449523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5124192909/10000000000) := sin_encl2 _ (365/64) (iadd (-5832449523/10000000000) (-5124192909/10000000000) (imul_py (-1096148761/2000000000) (-5475898627/10000000000) pt57.2 hd4.1 (by norm_num)) (imul_px (-175852859/5000000000) (175852859/5000000000) pt57.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8126444839/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8594752793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-5832449523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-5124192909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (626634363/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3613649741/10000000000) := imul_nn (626634363/2000000000) (3613649741/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1226121927/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-987822911/5000000000) := imul_px (-1226121927/5000000000) (-987822911/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1259403633/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1255707721/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (714119627/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2404033063/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5r : (2708684006625020061/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1088462860179783737/51200000000000000) := imul_nn (2708684006625020061/128000000000000000) (1088462860179783737/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2424345/1048576) (2526695/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (4835/2048) (51175/1048576) (by norm_num) hx5
  have hc5r : (-930916323/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3375943633/5000000000) := cos_encl2 _ (4835/2048) (isub (-930916323/1250000000) (-3375943633/5000000000) (imul_py (-710383901/1000000000) (-177384471/250000000) pt60.1 hd5.1 (by norm_num)) (imul_px (-171745787/5000000000) (171745787/5000000000) pt60.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (6683064323/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7384841797/10000000000) := sin_encl2 _ (4835/2048) (iadd (6683064323/10000000000) (7384841797/10000000000) (imul_nn (3514881047/5000000000) (3519072013/5000000000) pt60.2 hd5.1 (by norm_num)) (imul_nx (-346697771/10000000000) (346697771/10000000000) pt60.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-930916323/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3375943633/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (6683064323/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (7384841797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2723607807/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-34890177/156250000) := imul_px (-2723607807/10000000000) (-34890177/156250000) hp5 hc5 (by norm_num)
  have hi5 : (442042067/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2700754659/10000000000) := imul_nn (442042067/2000000000) (2700754659/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (92560269/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4045567277/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (578080847/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1501764157/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp64 rp65 h1 h2
  have hx6r : (3015531186709244643/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2423533858079071007/102400000000000000) := imul_nn (3015531186709244643/128000000000000000) (2423533858079071007/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (4938037/1048576) (5052107/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2439/512) (57035/1048576) (by norm_num) hx6
  have hc6r : (-6273431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (32994289/312500000) := cos_encl2 _ (2439/512) (isub (-6273431/2000000000) (32994289/312500000) (imul_nn (511845901/10000000000) (16018881/312500000) pt63.1 hd6.1 (by norm_num)) (imul_nx (-1060963/19531250) (1060963/19531250) pt63.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-10014735191/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-621512361/625000000) := sin_encl2 _ (2439/512) (iadd (-10014735191/10000000000) (-621512361/625000000) (imul_py (-4993426603/5000000000) (-9972079761/10000000000) pt63.2 hd6.1 (by norm_num)) (imul_px (-5576397/2000000000) (5576397/2000000000) pt63.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-6273431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (32994289/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-10014735191/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-621512361/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-10236013/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (17227189/500000000) := imul_px (-10236013/10000000000) (17227189/500000000) hp6 hc6 (by norm_num)
  have hi6 : (-3268098449/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2901286223/10000000000) := imul_px (-3268098449/10000000000) (-2901286223/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (287971339/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4390111057/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2512710021/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2303767281/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp67 rp68 h1 h2
  have hx7r : (3274966780858519857/128000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3290047584516776913/128000000000000000) := imul_nn (3274966780858519857/128000000000000000) (3290047584516776913/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (474665/1048576) (598487/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (131/256) (61911/1048576) (by norm_num) hx7
  have hc7r : (8414724669/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9008161033/10000000000) := cos_encl2 _ (131/256) (isub (8414724669/10000000000) (9008161033/10000000000) (imul_nn (4351922029/5000000000) (2179760411/2500000000) pt66.1 hd7.1 (by norm_num)) (imul_px (-289119389/10000000000) (289119389/10000000000) pt66.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1093358137/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5411563319/10000000000) := sin_encl2 _ (131/256) (iadd (1093358137/2500000000) (5411563319/10000000000) (imul_nn (4888230319/10000000000) (1224191387/2500000000) pt66.2 hd7.1 (by norm_num)) (imul_px (-514797771/10000000000) (514797771/10000000000) pt66.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (8414724669/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (9008161033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1093358137/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (5411563319/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (2208181503/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2669623847/10000000000) := imul_nn (2208181503/10000000000) (2669623847/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1147670689/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (801875013/5000000000) := imul_nn (1147670689/10000000000) (801875013/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (902390443/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (882466863/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (366038071/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1552821147/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-2647400589/10000000000) (-1409985067/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (48128286991/10000000000) (5127797567/625000000) hT hI7 (by norm_num)
  have e3 := icmul (15457270521/10000000000) (18687366929/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (60938156923/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (49661071467/5000000000) := iadd (60938156923/10000000000) (49661071467/5000000000) (iadd (22740443201/5000000000) (16126955201/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (59325121701/10000000000) (93251928039/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-2329231721/10000000000) (-1143868971/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (8033694823/10000000000) (5613125091/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4924274049/1000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (87547464937/10000000000) := isub (4924274049/1000000000) (87547464937/10000000000) (isub (3779311917/625000000) (1194764497/125000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1001108943/10000000000) (-690056719/10000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (3772519081/2500000000) (4236781807/2000000000) hT hi7 (by norm_num)
  have hY := iadd (14088967381/10000000000) (5123463079/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (181463353/62500000) (35263019683/10000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-30070313/500000000) (-35864709/1000000000) hM hi7 (by norm_num)
  have hYI := isub (2939278357/1000000000) (35864425943/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-174735080719/1000000000) (-865383605957/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1683/512) (49533691407/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-93295387679/2000000000) (-191092407167/5000000000) hw hr7 (by norm_num)
  have g2 := imul_nn (3772519081/10000000000) (7943965889/10000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-231352209657/5000000000) (-74848169689/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (181463353/250000000) (6611816191/5000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-280231390247/10000000000) (-198635079859/10000000000) hw hi7 (by norm_num)
  have hZI := isub (205893613979/10000000000) (293455022629/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2259142241/500000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (87822411049/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3376164197/1000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (76344585327/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2259142241/500000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3376164197/1000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (5/8) (11/16) (6763/512) (4972031/16777216) (2259142241/500000000) (3376164197/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (6763/512) ≤ t) (h4 : t ≤ (3397/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6763/512) ≤ t ∧ t ≤ (3397/256) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp52 rp53 h1 h2
  have hx2r : (2343877191060305841/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1177310486182576549/128000000000000000) := imul_nn (2343877191060305841/256000000000000000) (1177310486182576549/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (753023/262144) (764033/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (2963/1024) (5505/262144) (by norm_num) hx2
  have hc2r : (-2436378751/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-385610677/400000000) := cos_encl2 _ (2963/1024) (isub (-2436378751/2500000000) (-385610677/400000000) (imul_py (-1938791943/2000000000) (-4845911107/5000000000) pt69.1 hd2.1 (by norm_num)) (imul_px (-51555289/10000000000) (51555289/10000000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (281363857/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (33232459/125000000) := sin_encl2 _ (2963/1024) (iadd (281363857/1250000000) (33232459/125000000) (imul_nn (2454483123/10000000000) (2455024453/10000000000) pt69.2 hd2.1 (by norm_num)) (imul_nx (-203572267/10000000000) (203572267/10000000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2436378751/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-385610677/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (281363857/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (33232459/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6319186027/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5985919029/10000000000) := imul_px (-6319186027/10000000000) (-5985919029/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5459591/39062500) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (215485883/1250000000) := imul_nn (5459591/39062500) (215485883/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3680813973/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4014080971/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5459591/39062500) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (215485883/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp55 rp56 h1 h2
  have hx3r : (3714957454128062407/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3731985944608589603/256000000000000000) := imul_nn (3714957454128062407/256000000000000000) (3731985944608589603/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2039669/1048576) (2109579/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1013/512) (34955/1048576) (by norm_num) hx3
  have hc3r : (-2135598459/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3656932179/10000000000) := cos_encl2 _ (1013/512) (isub (-2135598459/5000000000) (-3656932179/10000000000) (imul_py (-198258307/500000000) (-3962962957/10000000000) pt70.1 hd3.1 (by norm_num)) (imul_px (-153015389/5000000000) (153015389/5000000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (9042993051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9312456991/10000000000) := sin_encl2 _ (1013/512) (iadd (9042993051/10000000000) (9312456991/10000000000) (imul_nn (1146896823/1250000000) (4590137729/5000000000) pt70.2 hd3.1 (by norm_num)) (imul_nx (-132181533/10000000000) (132181533/10000000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2135598459/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3656932179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (9042993051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9312456991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1074778373/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1718287849/10000000000) := imul_px (-1074778373/5000000000) (-1718287849/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4249043821/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2343330819/5000000000) := imul_nn (4249043821/10000000000) (2343330819/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1531257227/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1147896561/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5646699117/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3205274351/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp58 rp59 h1 h2
  have hx4r : (4687754382123756477/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (235462097236364483/12800000000000000) := imul_nn (4687754382123756477/256000000000000000) (235462097236364483/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (753023/131072) (764033/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (2963/512) (5505/131072) (by norm_num) hx4
  have hc4r : (4293452143/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1798896189/2000000000) := cos_encl2 _ (2963/512) (isub (4293452143/5000000000) (1798896189/2000000000) (imul_nn (8786814243/10000000000) (2198642747/2500000000) pt71.1 hd4.1 (by norm_num)) (imul_nx (-199909957/10000000000) (199909957/10000000000) pt71.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-80143/156250) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1096553291/2500000000) := sin_encl2 _ (2963/512) (iadd (-80143/156250) (-1096553291/2500000000) (imul_py (-1189945407/2500000000) (-297223971/625000000) pt71.2 hd4.1 (by norm_num)) (imul_px (-92342593/2500000000) (92342593/2500000000) pt71.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4293452143/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1798896189/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-80143/156250) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1096553291/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (662140629/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (945428697/2500000000) := imul_nn (662140629/2000000000) (945428697/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-1078271781/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-105694739/625000000) := imul_px (-1078271781/5000000000) (-105694739/625000000) hp4 hs4 (by norm_num)
  have hS4 : (1210490093/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (607750791/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (698031111/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2359716439/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5r : (10884628601785508421/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (546726058854166103/25600000000000000) := imul_nn (10884628601785508421/512000000000000000) (546726058854166103/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (315763/131072) (328589/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (2517/1024) (6413/131072) (by norm_num) hx5
  have hc5r : (-8062149393/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1486968529/2000000000) := cos_encl2 _ (2517/1024) (isub (-8062149393/10000000000) (-1486968529/2000000000) (imul_py (-3876568021/5000000000) (-1935963999/2500000000) pt72.1 hd5.1 (by norm_num)) (imul_px (-309013351/10000000000) (309013351/10000000000) pt72.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (2964432429/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6695104593/10000000000) := sin_encl2 _ (2517/1024) (iadd (2964432429/5000000000) (6695104593/10000000000) (imul_nn (6308204927/10000000000) (1578941131/2500000000) pt72.2 hd5.1 (by norm_num)) (imul_nx (-379340069/10000000000) (379340069/10000000000) pt72.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8062149393/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1486968529/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (2964432429/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (6695104593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2948456871/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2458837033/10000000000) := imul_px (-2948456871/10000000000) (-2458837033/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1960782921/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2448506741/10000000000) := imul_nn (1960782921/10000000000) (2448506741/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1893503501/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3618670877/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1362734619/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (7167939619/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp64 rp65 h1 h2
  have hx6r : (12117669290383019323/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1217321383394145233/51200000000000000) := imul_nn (12117669290383019323/512000000000000000) (1217321383394145233/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (315737/65536) (322855/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (4989/1024) (3559/65536) (by norm_num) hx6
  have hc6r : (1051539893/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1063093751/5000000000) := cos_encl2 _ (4989/1024) (isub (1051539893/10000000000) (1063093751/5000000000) (imul_nn (317538277/2000000000) (159003601/1000000000) pt73.1 hd6.1 (by norm_num)) (imul_nx (-134037873/2500000000) (134037873/2500000000) pt73.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9959128573/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4885936677/5000000000) := sin_encl2 _ (4989/1024) (iadd (-9959128573/10000000000) (-4885936677/5000000000) (imul_py (-9872780029/10000000000) (-4929110949/5000000000) pt73.2 hd6.1 (by norm_num)) (imul_px (-337299/39062500) (337299/39062500) pt73.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1051539893/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1063093751/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9959128573/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4885936677/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (153396899/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (693836627/10000000000) := imul_nn (153396899/5000000000) (693836627/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3249952397/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-142550471/500000000) := imul_px (-3249952397/10000000000) (-142550471/500000000) hp6 hs6 (by norm_num)
  have hS6 : (2200297299/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (269531719/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2200986079/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4316930199/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp67 rp68 h1 h2
  have hx7r : (13160190338054765177/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1652564194085981247/64000000000000000) := imul_nn (13160190338054765177/512000000000000000) (1652564194085981247/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (598477/1048576) (722483/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (645/1024) (62003/1048576) (by norm_num) hx7
  have hc7r : (77185289/100000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8429274673/10000000000) := cos_encl2 _ (645/1024) (isub (77185289/100000000) (8429274673/10000000000) (imul_nn (8066838141/10000000000) (1010120679/1250000000) pt74.1 hd7.1 (by norm_num)) (imul_px (-348309241/10000000000) (348309241/10000000000) pt74.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (5402369861/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3184166761/5000000000) := sin_encl2 _ (645/1024) (iadd (5402369861/10000000000) (3184166761/5000000000) (imul_nn (5880202751/10000000000) (736312579/1250000000) pt74.2 hd7.1 (by norm_num)) (imul_px (-47783289/1000000000) (47783289/1000000000) pt74.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (77185289/100000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (8429274673/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (5402369861/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3184166761/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1012743341/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2498067319/10000000000) := imul_nn (1012743341/5000000000) (2498067319/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1417683129/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1887294751/10000000000) := imul_nn (1417683129/10000000000) (1887294751/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (4225783981/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6810574823/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (452333651/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (124084499/200000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-2553965559/10000000000) (-660278747/5000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (23899472513/5000000000) (82327156857/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (7089203387/5000000000) (17486471233/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (59423386241/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (24623267649/2500000000) := iadd (59423386241/10000000000) (24623267649/2500000000) (iadd (45244979467/10000000000) (81006599363/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (55818314577/10000000000) (18074627089/2000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-2326584357/10000000000) (-1130834127/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (9923781903/10000000000) (13211063257/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (43738085447/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (82775937899/10000000000) := isub (43738085447/10000000000) (82775937899/10000000000) (isub (1779660897/312500000) (46349859901/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-187355049/2000000000) (-158241147/2500000000) hM hr7 (by norm_num)
  have u2 := imul_nn (18726154299/10000000000) (25043516677/10000000000) hT hi7 (by norm_num)
  have hY := iadd (8894689527/5000000000) (24410552089/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (13377310967/5000000000) (6629636471/2000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-176933883/2500000000) (-443025977/10000000000) hM hi7 (by norm_num)
  have hYI := isub (27197647911/10000000000) (33855917887/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-440845680237/2500000000) (-1746725807189/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (33022460937/10000000000) (12440185547/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-440504874609/10000000000) (-88449246489/2500000000) hw hr7 (by norm_num)
  have g2 := imul_nn (2340769287/5000000000) (4695659377/5000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-87164667207/2000000000) (-172202833601/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (6688655483/10000000000) (12430568383/10000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-13312091813/400000000) (-7738449087/312500000) hw hi7 (by norm_num)
  have hZI := isub (254319026267/10000000000) (86308215927/2500000000) g3 g4 (by norm_num)
  have hPR2 : (42029737147/10000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (85498313603/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (14918866979/5000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (73287028989/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (42029737147/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (14918866979/5000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (5/8) (11/16) (3397/256) (4972031/16777216) (42029737147/10000000000) (14918866979/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

end RB2_G4x_c9
end EM

#print axioms EM.RB2_G4x_c9.tile0
#print axioms EM.RB2_G4x_c9.tile1
#print axioms EM.RB2_G4x_c9.tile2
#print axioms EM.RB2_G4x_c9.tile3
#print axioms EM.RB2_G4x_c9.tile4
#print axioms EM.RB2_G4x_c9.tile5
