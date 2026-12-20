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
namespace RB2_GX_c1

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

theorem pt0 : ((3370485489/5000000000) ≤ Real.cos (851/1024) ∧ Real.cos (851/1024) ≤ (6740970979/10000000000)) ∧ ((1477285487/2000000000) ≤ Real.sin (851/1024) ∧ Real.sin (851/1024) ≤ (1846606859/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 6 8 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 5 8 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-454386429/625000000) ≤ Real.cos (1221/512) ∧ Real.cos (1221/512) ≤ (-7270182863/10000000000)) ∧ ((686618097/1000000000) ≤ Real.sin (1221/512) ∧ Real.sin (1221/512) ≤ (6866180971/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 6 8 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 5 8 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-36279979/400000000) ≤ Real.cos (3403/2048) ∧ Real.cos (3403/2048) ≤ (-453499737/5000000000)) ∧ ((4979391327/5000000000) ≤ Real.sin (3403/2048) ∧ Real.sin (3403/2048) ≤ (1991756531/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 6 8 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 5 8 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((4763835141/5000000000) ≤ Real.cos (3059/512) ∧ Real.cos (3059/512) ≤ (9527670283/10000000000)) ∧ ((-15185107/50000000) ≤ Real.sin (3059/512) ∧ Real.sin (3059/512) ≤ (-3037021399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 6 8 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 5 8 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-4986412419/5000000000) ≤ Real.cos (6585/2048) ∧ Real.cos (6585/2048) ≤ (-9972824837/10000000000)) ∧ ((-11511339/156250000) ≤ Real.sin (6585/2048) ∧ Real.sin (6585/2048) ≤ (-147345139/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 6 8 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 5 8 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((5906236577/10000000000) ≤ Real.cos (1923/2048) ∧ Real.cos (1923/2048) ≤ (2953118289/5000000000)) ∧ ((161389429/200000000) ≤ Real.sin (1923/2048) ∧ Real.sin (1923/2048) ≤ (8069471451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 5 8 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 4 8 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-8334688663/10000000000) ≤ Real.cos (5235/2048) ∧ Real.cos (5235/2048) ≤ (-4167344331/5000000000)) ∧ ((1381416051/2500000000) ≤ Real.sin (5235/2048) ∧ Real.sin (5235/2048) ≤ (1105132841/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 5 8 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 4 8 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-189245491/625000000) ≤ Real.cos (3847/2048) ∧ Real.cos (3847/2048) ≤ (-605585571/2000000000)) ∧ ((9530564143/10000000000) ≤ Real.sin (3847/2048) ∧ Real.sin (3847/2048) ≤ (595660259/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 5 8 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 4 8 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((199673921/200000000) ≤ Real.cos (12751/2048) ∧ Real.cos (12751/2048) ≤ (9983696051/10000000000)) ∧ ((-71350059/1250000000) ≤ Real.sin (12751/2048) ∧ Real.sin (12751/2048) ≤ (-570800471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 5 8 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 4 8 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-9379891679/10000000000) ≤ Real.cos (7159/2048) ∧ Real.cos (7159/2048) ≤ (-4689945839/5000000000)) ∧ ((-3466645657/10000000000) ≤ Real.sin (7159/2048) ∧ Real.sin (7159/2048) ≤ (-433330707/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 5 8 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 4 8 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((9768010539/10000000000) ≤ Real.cos (221/1024) ∧ Real.cos (221/1024) ≤ (488400527/500000000)) ∧ ((2141487823/10000000000) ≤ Real.sin (221/1024) ∧ Real.sin (221/1024) ≤ (133842989/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 5 8 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 4 8 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-9479027353/10000000000) ≤ Real.cos (2885/1024) ∧ Real.cos (2885/1024) ≤ (-1184878419/1250000000)) ∧ ((637119783/2000000000) ≤ Real.sin (2885/1024) ∧ Real.sin (2885/1024) ≤ (796399729/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 5 8 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 4 8 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((194670351/500000000) ≤ Real.cos (5235/1024) ∧ Real.cos (5235/1024) ≤ (3893407021/10000000000)) ∧ ((-115136727/125000000) ≤ Real.sin (5235/1024) ∧ Real.sin (5235/1024) ≤ (-9210938159/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 5 8 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 4 8 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 6 8 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 5 8 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt41 : ((49460389/78125000) ≤ Real.cos (1813/2048) ∧ Real.cos (1813/2048) ≤ (6330929793/10000000000)) ∧ ((7740757583/10000000000) ≤ Real.sin (1813/2048) ∧ Real.sin (1813/2048) ≤ (483797349/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp42 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt44 : ((-244676663/312500000) ≤ Real.cos (5059/2048) ∧ Real.cos (5059/2048) ≤ (-1565930643/2000000000)) ∧ ((777581693/1250000000) ≤ Real.sin (5059/2048) ∧ Real.sin (5059/2048) ≤ (1244130709/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp45 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 4 4 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 3 4 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt47 : ((-494769899/2500000000) ≤ Real.cos (3625/2048) ∧ Real.cos (3625/2048) ≤ (-395815919/2000000000)) ∧ ((392088243/400000000) ≤ Real.sin (3625/2048) ∧ Real.sin (3625/2048) ≤ (2450551519/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp48 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 4 4 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 3 4 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt50 : ((4916875027/5000000000) ≤ Real.cos (6247/1024) ∧ Real.cos (6247/1024) ≤ (1966750011/2000000000)) ∧ ((-56745731/312500000) ≤ Real.sin (6247/1024) ∧ Real.sin (6247/1024) ≤ (-1815863391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 4 4 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 3 4 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt53 : ((-9772155591/10000000000) ≤ Real.cos (859/256) ∧ Real.cos (859/256) ≤ (-977215559/1000000000)) ∧ ((-1061246333/5000000000) ≤ Real.sin (859/256) ∧ Real.sin (859/256) ≤ (-424498533/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp54 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 4 4 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 3 4 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt56 : ((9979849089/10000000000) ≤ Real.cos (6499/1024) ∧ Real.cos (6499/1024) ≤ (997984909/1000000000)) ∧ ((79314657/1250000000) ≤ Real.sin (6499/1024) ∧ Real.sin (6499/1024) ≤ (634517257/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 7 (by norm_num) (1) 4 4 (2396743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 3 4 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((2614665863/5000000000) ≤ Real.cos (1045/1024) ∧ Real.cos (1045/1024) ≤ (5229331727/10000000000)) ∧ ((4261868419/5000000000) ≤ Real.sin (1045/1024) ∧ Real.sin (1045/1024) ≤ (8523736839/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-89758581/100000000) ≤ Real.cos (5499/2048) ∧ Real.cos (5499/2048) ≤ (-8975858099/10000000000)) ∧ ((4408397823/10000000000) ≤ Real.sin (5499/2048) ∧ Real.sin (5499/2048) ≤ (4305076/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((-4530817939/10000000000) ≤ Real.cos (1045/512) ∧ Real.cos (1045/512) ≤ (-2265408969/5000000000)) ∧ ((1114336187/1250000000) ≤ Real.sin (1045/512) ∧ Real.sin (1045/512) ≤ (8914689497/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((991386291/1000000000) ≤ Real.cos (269/2048) ∧ Real.cos (269/2048) ≤ (9913862911/10000000000)) ∧ ((130970309/1000000000) ≤ Real.sin (269/2048) ∧ Real.sin (269/2048) ≤ (1309703091/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-8451376247/10000000000) ≤ Real.cos (7589/2048) ∧ Real.cos (7589/2048) ≤ (-4225688123/5000000000)) ∧ ((-213819511/400000000) ≤ Real.sin (7589/2048) ∧ Real.sin (7589/2048) ≤ (-2672743887/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((4515530507/5000000000) ≤ Real.cos (909/2048) ∧ Real.cos (909/2048) ≤ (1806212203/2000000000)) ∧ ((4294174769/10000000000) ≤ Real.sin (909/2048) ∧ Real.sin (909/2048) ≤ (429417477/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((-1245946249/1250000000) ≤ Real.cos (6269/2048) ∧ Real.cos (6269/2048) ≤ (-9967569991/10000000000)) ∧ ((402351979/5000000000) ≤ Real.sin (6269/2048) ∧ Real.sin (6269/2048) ≤ (804703959/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((297493697/625000000) ≤ Real.cos (2201/2048) ∧ Real.cos (2201/2048) ≤ (4759899153/10000000000)) ∧ ((439725369/500000000) ≤ Real.sin (2201/2048) ∧ Real.sin (2201/2048) ≤ (8794507381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-1864222909/2000000000) ≤ Real.cos (5675/2048) ∧ Real.cos (5675/2048) ≤ (-582569659/625000000)) ∧ ((1810857783/5000000000) ≤ Real.sin (5675/2048) ∧ Real.sin (5675/2048) ≤ (3621715567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((-43716667/80000000) ≤ Real.cos (4401/2048) ∧ Real.cos (4401/2048) ≤ (-2732291687/5000000000)) ∧ ((523428931/625000000) ≤ Real.sin (4401/2048) ∧ Real.sin (4401/2048) ≤ (8374862897/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((967074409/1000000000) ≤ Real.cos (527/2048) ∧ Real.cos (527/2048) ≤ (9670744091/10000000000)) ∧ ((318117233/1250000000) ≤ Real.sin (527/2048) ∧ Real.sin (527/2048) ≤ (508987573/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-47656481/62500000) ≤ Real.cos (7875/2048) ∧ Real.cos (7875/2048) ≤ (-7625036959/10000000000)) ∧ ((-6469838589/10000000000) ≤ Real.sin (7875/2048) ∧ Real.sin (7875/2048) ≤ (-1617459647/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((1034692733/1250000000) ≤ Real.cos (305/512) ∧ Real.cos (305/512) ≤ (1655508373/2000000000)) ∧ ((2805454539/5000000000) ≤ Real.sin (305/512) ∧ Real.sin (305/512) ≤ (5610909079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-9966365933/10000000000) ≤ Real.cos (3301/1024) ∧ Real.cos (3301/1024) ≤ (-2491591483/2500000000)) ∧ ((-409740801/5000000000) ≤ Real.sin (3301/1024) ∧ Real.sin (3301/1024) ≤ (-819481601/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((737333767/1000000000) ≤ Real.cos (11349/2048) ∧ Real.cos (11349/2048) ≤ (7373337671/10000000000)) ∧ ((-6755286197/10000000000) ≤ Real.sin (11349/2048) ∧ Real.sin (11349/2048) ≤ (-1688821549/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((2499282333/5000000000) ≤ Real.cos (2145/2048) ∧ Real.cos (2145/2048) ≤ (4998564667/10000000000)) ∧ ((8661082569/10000000000) ≤ Real.sin (2145/2048) ∧ Real.sin (2145/2048) ≤ (866108257/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-1144617289/1250000000) ≤ Real.cos (5587/2048) ∧ Real.cos (5587/2048) ≤ (-9156938311/10000000000)) ∧ ((160750643/400000000) ≤ Real.sin (5587/2048) ∧ Real.sin (5587/2048) ≤ (1004691519/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-1000574051/2000000000) ≤ Real.cos (2145/1024) ∧ Real.cos (2145/1024) ≤ (-2501435127/5000000000)) ∧ ((8658596261/10000000000) ≤ Real.sin (2145/1024) ∧ Real.sin (2145/1024) ≤ (4329298131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((9811761263/10000000000) ≤ Real.cos (199/1024) ∧ Real.cos (199/1024) ≤ (613235079/625000000)) ∧ ((1931150153/10000000000) ≤ Real.sin (199/1024) ∧ Real.sin (199/1024) ≤ (965575077/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-8057841311/10000000000) ≤ Real.cos (1933/512) ∧ Real.cos (1933/512) ≤ (-805784131/1000000000)) ∧ ((-5922093669/10000000000) ≤ Real.sin (1933/512) ∧ Real.sin (1933/512) ≤ (-1480523417/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((2169523687/2500000000) ≤ Real.cos (1065/2048) ∧ Real.cos (1065/2048) ≤ (8678094749/10000000000)) ∧ ((4968970873/10000000000) ≤ Real.sin (1065/2048) ∧ Real.sin (1065/2048) ≤ (2484485437/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((4276487533/10000000000) ≤ Real.cos (289/256) ∧ Real.cos (289/256) ≤ (2138243767/5000000000)) ∧ ((9039449893/10000000000) ≤ Real.sin (289/256) ∧ Real.sin (289/256) ≤ (4519724947/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-4798101081/5000000000) ≤ Real.cos (2925/1024) ∧ Real.cos (2925/1024) ≤ (-9596202161/10000000000)) ∧ ((1406494229/5000000000) ≤ Real.sin (2925/1024) ∧ Real.sin (2925/1024) ≤ (2812988459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-6338555013/10000000000) ≤ Real.cos (4623/2048) ∧ Real.cos (4623/2048) ≤ (-1584638753/2500000000)) ∧ ((61876119/80000000) ≤ Real.sin (4623/2048) ∧ Real.sin (4623/2048) ≤ (1933628719/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((9276177501/10000000000) ≤ Real.cos (49/128) ∧ Real.cos (49/128) ≤ (4638088751/5000000000)) ∧ ((1867654341/5000000000) ≤ Real.sin (49/128) ∧ Real.sin (49/128) ≤ (3735308683/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-3323295357/5000000000) ≤ Real.cos (4081/1024) ∧ Real.cos (4081/1024) ≤ (-6646590713/10000000000)) ∧ ((-3735733927/5000000000) ≤ Real.sin (4081/1024) ∧ Real.sin (4081/1024) ≤ (-7471467853/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((7330187981/10000000000) ≤ Real.cos (383/512) ∧ Real.cos (383/512) ≤ (3665093991/5000000000)) ∧ ((6802083809/10000000000) ≤ Real.sin (383/512) ∧ Real.sin (383/512) ≤ (680208381/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-2425562779/2500000000) ≤ Real.cos (6935/2048) ∧ Real.cos (6935/2048) ≤ (-1940450223/2000000000)) ∧ ((-2422049399/10000000000) ≤ Real.sin (6935/2048) ∧ Real.sin (6935/2048) ≤ (-1211024699/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((2105013579/2500000000) ≤ Real.cos (11701/2048) ∧ Real.cos (11701/2048) ≤ (8420054317/10000000000)) ∧ ((-2697345237/5000000000) ≤ Real.sin (11701/2048) ∧ Real.sin (11701/2048) ≤ (-5394690473/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((590432177/10000000000) ≤ Real.cos (387/256) ∧ Real.cos (387/256) ≤ (295216089/5000000000)) ∧ ((4991277137/5000000000) ≤ Real.sin (387/256) ∧ Real.sin (387/256) ≤ (399302171/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 5 8 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 4 8 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (77/4) ≤ t) (h4 : t ≤ (621/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (77/4) ≤ t ∧ t ≤ (621/32) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (26686166451522039/2000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (215222199564138957/16000000000000000) := imul_nn (26686166451522039/2000000000000000) (215222199564138957/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (101805/131072) (116051/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (851/1024) (7123/131072) (by norm_num) hx2
  have hc2r : (1582401909/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7142380301/10000000000) := cos_encl2 _ (851/1024) (isub (1582401909/2500000000) (7142380301/10000000000) (imul_nn (3365508479/5000000000) (6740970979/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-200704661/5000000000) (200704661/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (7009187783/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876379979/5000000000) := sin_encl2 _ (851/1024) (iadd (7009187783/10000000000) (3876379979/5000000000) (imul_nn (1475104061/2000000000) (1846606859/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-183166261/5000000000) (183166261/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (1582401909/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7142380301/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (7009187783/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3876379979/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (3763606343/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (115781541/250000000) := imul_nn (3763606343/10000000000) (115781541/250000000) hp2 hc2 (by norm_num)
  have hi2 : (2083843511/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2513521983/5000000000) := imul_nn (2083843511/5000000000) (2513521983/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (13763606343/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (365781541/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2083843511/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2513521983/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (42296573113686353/2000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (682238231263448379/32000000000000000) := imul_nn (42296573113686353/2000000000000000) (682238231263448379/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2410391/1048576) (2590825/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1221/512) (90217/1048576) (by norm_num) hx3
  have hc3r : (-3930466421/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1663131053/2500000000) := cos_encl2 _ (1221/512) (isub (-3930466421/5000000000) (-1663131053/2500000000) (imul_py (-454386429/625000000) (-724327419/1000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-295374989/5000000000) (295374989/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3107629129/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7491690317/10000000000) := sin_encl2 _ (1221/512) (iadd (3107629129/5000000000) (7491690317/10000000000) (imul_nn (1710191901/2500000000) (6866180971/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-312754673/5000000000) (312754673/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-3930466421/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1663131053/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3107629129/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7491690317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3956155977/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2918403821/10000000000) := imul_px (-3956155977/10000000000) (-2918403821/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (340822387/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3770328029/10000000000) := imul_nn (340822387/1250000000) (3770328029/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4903725183/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (11712857819/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3447133059/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1759474399/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (53372332903079883/2000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (43044439912800219/1600000000000000) := imul_nn (53372332903079883/2000000000000000) (43044439912800219/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1628651/1048576) (1856021/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3403/2048) (113685/1048576) (by norm_num) hx4
  have hc4r : (-1986715401/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (22255893/1250000000) := cos_encl2 _ (3403/2048) (isub (-1986715401/10000000000) (22255893/1250000000) (imul_py (-36279979/400000000) (-450834391/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-539857963/5000000000) (539857963/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9801916591/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5028559073/5000000000) := sin_encl2 _ (3403/2048) (iadd (9801916591/10000000000) (5028559073/5000000000) (imul_nn (4950126041/5000000000) (1991756531/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-98335491/10000000000) (98335491/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-1986715401/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (22255893/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9801916591/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5028559073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-417655619/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (74859631/10000000000) := imul_px (-417655619/5000000000) (74859631/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (138619973/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (211424943/500000000) := imul_nn (138619973/400000000) (211424943/500000000) hp4 hs4 (by norm_num)
  have hS4 : (1121517391/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (235754349/200000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (10359765443/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2605174171/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (123926719257353859/4000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (99946094362212879/3200000000000000) := imul_nn (123926719257353859/4000000000000000) (99946094362212879/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (6132911/1048576) (6396753/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3059/512) (131921/1048576) (by norm_num) hx5
  have hc5r : (2267545323/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4954878471/5000000000) := cos_encl2 _ (3059/512) (isub (2267545323/2500000000) (4954878471/5000000000) (imul_nn (9452267951/10000000000) (9527670283/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-382086659/10000000000) (382086659/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-84713889/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7257253/40000000) := sin_encl2 _ (3059/512) (iadd (-84713889/200000000) (-7257253/40000000) (imul_py (-15185107/50000000) (-30129863/100000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-23973461/200000000) (23973461/200000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (2267545323/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4954878471/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-84713889/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7257253/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (135630767/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (3624156477/10000000000) := imul_nn (135630767/500000000) (3624156477/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-30981223/200000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-542605907/10000000000) := imul_px (-30981223/200000000) (-542605907/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2921188617/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15411873927/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8810704293/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3120816237/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (137965479130488317/4000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (222536526078234969/6400000000000000) := imul_nn (137965479130488317/4000000000000000) (222536526078234969/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (3224635/1048576) (3518405/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6585/2048) (146885/1048576) (by norm_num) hx6
  have hc6r : (-10076025707/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-390871117/400000000) := cos_encl2 _ (6585/2048) (isub (-10076025707/10000000000) (-390871117/400000000) (imul_py (-4986412419/5000000000) (-4937489397/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-103200869/10000000000) (103200869/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2133723507/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (667500329/10000000000) := sin_encl2 _ (6585/2048) (iadd (-2133723507/10000000000) (667500329/10000000000) (imul_py (-11511339/156250000) (-364748741/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1396997811/10000000000) (1396997811/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-10076025707/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-390871117/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2133723507/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (667500329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3288099321/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2548941599/10000000000) := imul_px (-3288099321/10000000000) (-2548941599/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-174073961/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (217824711/10000000000) := imul_px (-174073961/2500000000) (217824711/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (8396655147/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1607866541/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (8114408449/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (12701089659/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-4823599623/10000000000) (-1049581893/5000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (156202362643/10000000000) (49296104239/2000000000) hT hI6 (by norm_num)
  have e3 := icmul (-9864297963/5000000000) (-7646824797/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (65825083547/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (45817541563/2000000000) := iadd (65825083547/5000000000) (45817541563/2000000000) (iadd (7568938151/500000000) (244381357409/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (161635611579/10000000000) (249621280491/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-4762908623/10000000000) (-7924227/39062500) hM hI6 (by norm_num)
  have f3 := icmul (-522221883/1250000000) (653474133/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (6494290617/400000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (129280982089/5000000000) := isub (6494290617/400000000) (129280982089/5000000000) (isub (163664213691/10000000000) (127192094557/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (637235399/10000000000) (616518623/5000000000) hM hr6 (by norm_num)
  have u2 := imul_px (-13512491223/10000000000) (2113580399/5000000000) hT hi6 (by norm_num)
  have hY := iadd (-804703489/625000000) (1365049511/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-63809677449/10000000000) (-2453356289/500000000) hT hr6 (by norm_num)
  have v2 := imul_nx (-81684267/10000000000) (130555471/5000000000) hM hi6 (by norm_num)
  have hYI := isub (-64070788391/10000000000) (-48985441513/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-385929/1024) (-11863/32) hm hsq (by norm_num)
  have hwi := imul_nn (77/16) (621/64) hT h2s (by norm_num)
  have g1 := imul_nx (236235110851/2500000000) (1239231330913/10000000000) hw hr6 (by norm_num)
  have g2 := imul_px (-1689061403/2500000000) (2113580399/10000000000) hwi hi6 (by norm_num)
  have hZ := iadd (29318256181/312500000) (77584056957/625000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1276193549/400000000) (-2453356289/2000000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (-41047301217/5000000000) (65605653999/2500000000) hw hi6 (by norm_num)
  have hZI := isub (-294327454721/10000000000) (69827820989/10000000000) g3 g4 (by norm_num)
  have hPR2 : (17743800519/1250000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (252766237273/10000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (36552420973/2000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (145783594611/5000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (17743800519/1250000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (36552420973/2000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (5/8) (3/4) (621/32) (1368723/4194304) (17743800519/1250000000) (36552420973/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (621/32) ≤ t) (h4 : t ≤ (313/16)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (621/32) ≤ t ∧ t ≤ (313/16) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2r : (215222199563573847/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (108477533757770521/8000000000000000) := imul_nn (215222199563573847/16000000000000000) (108477533757770521/8000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (115947/131072) (130197/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (1923/2048) (7125/131072) (by norm_num) hx2
  have hc2r : (5458858347/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (396555531/625000000) := cos_encl2 _ (1923/2048) (isub (5458858347/10000000000) (396555531/625000000) (imul_nn (1179502053/2000000000) (2953118289/5000000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-219325959/5000000000) (219325959/5000000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1934122331/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8390531141/10000000000) := sin_encl2 _ (1923/2048) (iadd (1934122331/2500000000) (8390531141/10000000000) (imul_nn (4028774507/5000000000) (8069471451/10000000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-32105969/1000000000) (32105969/1000000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (5458858347/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (396555531/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1934122331/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (8390531141/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (3539630847/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (224325737/500000000) := imul_nn (3539630847/10000000000) (224325737/500000000) hp2 hc2 (by norm_num)
  have hi2 : (78382679/156250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5933002867/10000000000) := imul_nn (78382679/156250000) (5933002867/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (13539630847/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (724325737/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (78382679/156250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5933002867/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp19 rp20 h1 h2
  have hx3r : (341119115631158769/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (343865646353396687/16000000000000000) := imul_nn (341119115631158769/16000000000000000) (343865646353396687/16000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (323781/131072) (346299/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5235/2048) (11259/131072) (by norm_num) hx3
  have hc3r : (-2202334911/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3914644051/5000000000) := cos_encl2 _ (5235/2048) (isub (-2202334911/2500000000) (-3914644051/5000000000) (imul_py (-8334688663/10000000000) (-8303939083/10000000000) pt18.1 hd3.1 (by norm_num)) (imul_px (-474650981/10000000000) (474650981/10000000000) pt18.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4789333733/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6241608569/10000000000) := sin_encl2 _ (5235/2048) (iadd (4789333733/10000000000) (6241608569/10000000000) (imul_nn (5505278097/10000000000) (1105132841/2000000000) pt18.2 hd3.1 (by norm_num)) (imul_nx (-178986091/2500000000) (178986091/2500000000) pt18.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2202334911/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3914644051/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4789333733/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6241608569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5086076099/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1970113929/5000000000) := imul_px (-5086076099/10000000000) (-1970113929/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1205158499/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3603595439/10000000000) := imul_nn (1205158499/5000000000) (3603595439/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2113388687/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5273143441/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3713404227/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4768299153/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp22 rp23 h1 h2
  have hx4r : (430444399127436459/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (21695506751540207/800000000000000) := imul_nn (430444399127436459/16000000000000000) (21695506751540207/800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1856011/1048576) (2083317/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3847/2048) (113653/1048576) (by norm_num) hx4
  have hc4r : (-4060926139/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977143603/10000000000) := cos_encl2 _ (3847/2048) (isub (-4060926139/10000000000) (-1977143603/10000000000) (imul_py (-189245491/625000000) (-1505070943/5000000000) pt21.1 hd4.1 (by norm_num)) (imul_px (-1032998283/10000000000) (1032998283/10000000000) pt21.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (142912359/156250000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9858755029/10000000000) := sin_encl2 _ (3847/2048) (iadd (142912359/156250000) (9858755029/10000000000) (imul_nn (9474581861/10000000000) (595660259/625000000) pt21.2 hd4.1 (by norm_num)) (imul_nx (-65638177/2000000000) (65638177/2000000000) pt21.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4060926139/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1977143603/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (142912359/156250000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9858755029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1015231777/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-831286201/10000000000) := imul_px (-1015231777/5000000000) (-831286201/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (769116477/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (492937869/1000000000) := imul_nn (769116477/2000000000) (492937869/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (3211545597/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9715000681/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11272390839/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3616494249/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp25 rp26 h1 h2
  have hx5r : (999460943620996707/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (50375406659215187/1600000000000000) := imul_nn (999460943620996707/32000000000000000) (50375406659215187/1600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (6396581/1048576) (6660443/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (12751/2048) (131931/1048576) (by norm_num) hx5
  have hc5r : (9832855073/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5027756857/5000000000) := cos_encl2 _ (12751/2048) (isub (9832855073/10000000000) (5027756857/5000000000) (imul_nn (309521023/312500000) (9983696051/10000000000) pt24.1 hd5.1 (by norm_num)) (imul_nx (-71817663/10000000000) (71817663/10000000000) pt24.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-365388237/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (689858263/10000000000) := sin_encl2 _ (12751/2048) (iadd (-365388237/2000000000) (689858263/10000000000) (imul_py (-71350059/1250000000) (-11325649/200000000) pt24.2 hd5.1 (by norm_num)) (imul_px (-1256140713/10000000000) (1256140713/10000000000) pt24.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (9832855073/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (5027756857/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-365388237/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (689858263/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (449503663/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (4496964187/10000000000) := imul_nn (449503663/1250000000) (4496964187/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-408516627/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (154257057/5000000000) := imul_px (-408516627/5000000000) (154257057/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (5009560249/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3552991217/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2091071517/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1477449111/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp28 rp29 h1 h2
  have hx6r : (1112682630390042141/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (112164142773731957/3200000000000000) := imul_nn (1112682630390042141/32000000000000000) (112164142773731957/3200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (1759197/524288) (1906211/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (7159/2048) (73507/524288) (by norm_num) hx6
  have hc6r : (-9865927451/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8801665571/10000000000) := cos_encl2 _ (7159/2048) (isub (-9865927451/10000000000) (-8801665571/10000000000) (imul_py (-9379891679/10000000000) (-9287701343/10000000000) pt27.1 hd6.1 (by norm_num)) (imul_nx (-121508943/2500000000) (121508943/2500000000) pt27.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-191269563/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-423496057/2000000000) := sin_encl2 _ (7159/2048) (iadd (-191269563/400000000) (-423496057/2000000000) (imul_py (-3466645657/10000000000) (-3432573703/10000000000) pt27.2 hd6.1 (by norm_num)) (imul_nx (-657546709/5000000000) (657546709/5000000000) pt27.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-9865927451/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8801665571/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-191269563/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-423496057/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-4027749339/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1436118019/5000000000) := imul_px (-4027749339/10000000000) (-1436118019/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-488034361/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-690994577/10000000000) := imul_px (-488034361/2500000000) (-690994577/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (5991371159/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1133972883/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (8503220141/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (14083496533/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp31 rp32 h1 h2
  have hx7r : (1208410202562769359/32000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (152267469163647963/4000000000000000) := imul_nn (1208410202562769359/32000000000000000) (152267469163647963/4000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (66797/1048576) (385811/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (221/1024) (159507/1048576) (by norm_num) hx7
  have hc7r : (9329237351/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2018753761/2000000000) := cos_encl2 _ (221/1024) (isub (9329237351/10000000000) (2018753761/2000000000) (imul_nn (301718613/312500000) (488400527/500000000) pt30.1 hd7.1 (by norm_num)) (imul_px (-65151653/2000000000) (65151653/2000000000) pt30.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (157705859/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3627375407/10000000000) := sin_encl2 _ (221/1024) (iadd (157705859/2500000000) (3627375407/10000000000) (imul_nn (2116711019/10000000000) (133842989/625000000) pt30.2 hd7.1 (by norm_num)) (imul_px (-1485887583/10000000000) (1485887583/10000000000) pt30.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (9329237351/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2018753761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (157705859/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3627375407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (691193501/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (3815087449/10000000000) := imul_nn (691193501/2500000000) (3815087449/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (186948211/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1371019553/10000000000) := imul_nn (186948211/10000000000) (1371019553/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (8756145163/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (15154816279/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (271567761/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (7727258043/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp34 rp35 h1 h2
  have hx8r : (1291333197382597521/32000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (650865202546067551/16000000000000000) := imul_nn (1291333197382597521/32000000000000000) (650865202546067551/16000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (2783753/1048576) (3124727/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2885/1024) (170487/1048576) (by norm_num) hx8
  have hc8r : (-9996970929/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1104474219/1250000000) := cos_encl2 _ (2885/1024) (isub (-9996970929/10000000000) (-1104474219/1250000000) (imul_py (-9479027353/10000000000) (-584608583/625000000) pt33.1 hd8.1 (by norm_num)) (imul_px (-64742947/1250000000) (64742947/1250000000) pt33.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (80115333/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1181696297/2500000000) := sin_encl2 _ (2885/1024) (iadd (80115333/500000000) (1181696297/2500000000) (imul_nn (785873233/2500000000) (796399729/2500000000) pt33.2 hd8.1 (by norm_num)) (imul_nx (-48162071/312500000) (48162071/312500000) pt33.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9996970929/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1104474219/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (80115333/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1181696297/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3534464397/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2408873801/10000000000) := imul_px (-3534464397/10000000000) (-2408873801/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (436831669/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (835585803/5000000000) := imul_nn (436831669/10000000000) (835585803/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (2610840383/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6372971239/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (9127000021/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4281421923/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp37 rp38 h1 h2
  have hx9r : (341119115631302841/8000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (687731292706515743/16000000000000000) := imul_nn (341119115631302841/8000000000000000) (687731292706515743/16000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 6 (5180497/1048576) (5540783/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5235/1024) (180143/1048576) (by norm_num) hx9
  have hc9r : (563383157/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1095165099/2000000000) := cos_encl2 _ (5235/1024) (isub (563383157/2500000000) (1095165099/2000000000) (imul_nn (1917975551/5000000000) (3893407021/10000000000) pt36.1 hd9.1 (by norm_num)) (imul_nx (-791209237/5000000000) (791209237/5000000000) pt36.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-308744273/312500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4203065807/5000000000) := sin_encl2 _ (5235/1024) (iadd (-308744273/312500000) (-4203065807/5000000000) (imul_py (-115136727/125000000) (-907501019/1000000000) pt36.2 hd9.1 (by norm_num)) (imul_px (-41804911/625000000) (41804911/625000000) pt36.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (563383157/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1095165099/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-308744273/312500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4203065807/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (114154243/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (456319009/2500000000) := imul_nn (114154243/2000000000) (456319009/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-411659227/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2129091853/10000000000) := imul_px (-411659227/1250000000) (-2129091853/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (5792451981/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7285609257/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1166745241/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14996595839/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-7285609257/10000000000) (-543042373/2500000000) hM hS9 (by norm_num)
  have e2 := imul_nn (22642149833/2000000000) (293370906101/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (1027388187/2000000000) (4106871081/2500000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (111062080843/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (307626220933/10000000000) := iadd (111062080843/10000000000) (307626220933/10000000000) (iadd (26481284977/2500000000) (291198736609/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14051221407/1250000000) (285049462181/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-23432181/31250000) (-1093823663/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (-3704933043/1250000000) (-19161826677/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (133759245259/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (64437444889/2000000000) := isub (133759245259/10000000000) (64437444889/2000000000) (isub (57298709291/5000000000) (292547760101/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-456319009/5000000000) (-42807841/2000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-32212334513/5000000000) (-10329422193/2500000000) hT hi9 (by norm_num)
  have hY := iadd (-16334326761/2500000000) (-41531727977/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (11076528891/10000000000) (7141392491/2000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (199602361/2500000000) (411659227/2500000000) hM hi9 (by norm_num)
  have hYI := isub (9429891983/10000000000) (34908553011/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-98049/256) (-385833/1024) hm hsq (by norm_num)
  have hwi := imul_nn (0) (313/64) hT h2s (by norm_num)
  have g1 := imul_py (-699087851773/10000000000) (-43012181679/2000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-16106167257/10000000000) (0) hwi hi9 (by norm_num)
  have hZ := iadd (-71519401903/1000000000) (-43012181679/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (4463370307/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (802220602459/10000000000) (1261336735879/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-1261336735879/10000000000) (-158658772369/2000000000) g3 g4 (by norm_num)
  have hPR2 : (31301444497/2500000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (84575892437/2500000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (52312962451/5000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (310126964919/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (31301444497/2500000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (52312962451/5000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (1/2) (5/8) (313/16) (699051/2097152) (31301444497/2500000000) (52312962451/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (621/32) ≤ t) (h4 : t ≤ (313/16)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (621/32) ≤ t ∧ t ≤ (313/16) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (215222199563573847/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (108477533757770521/8000000000000000) := imul_nn (215222199563573847/16000000000000000) (108477533757770521/8000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (115947/131072) (130197/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (1923/2048) (7125/131072) (by norm_num) hx2
  have hc2r : (5458858347/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (396555531/625000000) := cos_encl2 _ (1923/2048) (isub (5458858347/10000000000) (396555531/625000000) (imul_nn (1179502053/2000000000) (2953118289/5000000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-219325959/5000000000) (219325959/5000000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1934122331/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8390531141/10000000000) := sin_encl2 _ (1923/2048) (iadd (1934122331/2500000000) (8390531141/10000000000) (imul_nn (4028774507/5000000000) (8069471451/10000000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-32105969/1000000000) (32105969/1000000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (5458858347/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (396555531/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1934122331/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (8390531141/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (1622927919/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (411415207/1000000000) := imul_nn (1622927919/5000000000) (411415207/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (920028601/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5440587503/10000000000) := imul_nn (920028601/2000000000) (5440587503/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (6622927919/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1411415207/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (920028601/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5440587503/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (341119115631158769/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (343865646353396687/16000000000000000) := imul_nn (341119115631158769/16000000000000000) (343865646353396687/16000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (323781/131072) (346299/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5235/2048) (11259/131072) (by norm_num) hx3
  have hc3r : (-2202334911/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3914644051/5000000000) := cos_encl2 _ (5235/2048) (isub (-2202334911/2500000000) (-3914644051/5000000000) (imul_py (-8334688663/10000000000) (-8303939083/10000000000) pt18.1 hd3.1 (by norm_num)) (imul_px (-474650981/10000000000) (474650981/10000000000) pt18.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4789333733/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6241608569/10000000000) := sin_encl2 _ (5235/2048) (iadd (4789333733/10000000000) (6241608569/10000000000) (imul_nn (5505278097/10000000000) (1105132841/2000000000) pt18.2 hd3.1 (by norm_num)) (imul_nx (-178986091/2500000000) (178986091/2500000000) pt18.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2202334911/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3914644051/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4789333733/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6241608569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-177338351/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3434639783/10000000000) := imul_px (-177338351/400000000) (-3434639783/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (525259639/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3141201883/10000000000) := imul_nn (525259639/2500000000) (3141201883/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8812397063/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10679512287/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6701181561/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4290894693/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (430444399127436459/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (21695506751540207/800000000000000) := imul_nn (430444399127436459/16000000000000000) (21695506751540207/800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1856011/1048576) (2083317/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3847/2048) (113653/1048576) (by norm_num) hx4
  have hc4r : (-4060926139/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977143603/10000000000) := cos_encl2 _ (3847/2048) (isub (-4060926139/10000000000) (-1977143603/10000000000) (imul_py (-189245491/625000000) (-1505070943/5000000000) pt21.1 hd4.1 (by norm_num)) (imul_px (-1032998283/10000000000) (1032998283/10000000000) pt21.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (142912359/156250000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9858755029/10000000000) := sin_encl2 _ (3847/2048) (iadd (142912359/156250000) (9858755029/10000000000) (imul_nn (9474581861/10000000000) (595660259/625000000) pt21.2 hd4.1 (by norm_num)) (imul_nx (-65638177/2000000000) (65638177/2000000000) pt21.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4060926139/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1977143603/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (142912359/156250000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9858755029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1707409747/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-699025517/10000000000) := imul_px (-1707409747/10000000000) (-699025517/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1616868061/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1036274353/2500000000) := imul_nn (1616868061/5000000000) (1036274353/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1776246829/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (998048677/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (9934917683/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6363443399/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (999460943620996707/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (50375406659215187/1600000000000000) := imul_nn (999460943620996707/32000000000000000) (50375406659215187/1600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (6396581/1048576) (6660443/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (12751/2048) (131931/1048576) (by norm_num) hx5
  have hc5r : (9832855073/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5027756857/5000000000) := cos_encl2 _ (12751/2048) (isub (9832855073/10000000000) (5027756857/5000000000) (imul_nn (309521023/312500000) (9983696051/10000000000) pt24.1 hd5.1 (by norm_num)) (imul_nx (-71817663/10000000000) (71817663/10000000000) pt24.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-365388237/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (689858263/10000000000) := sin_encl2 _ (12751/2048) (iadd (-365388237/2000000000) (689858263/10000000000) (imul_py (-71350059/1250000000) (-11325649/200000000) pt24.2 hd5.1 (by norm_num)) (imul_px (-1256140713/10000000000) (1256140713/10000000000) pt24.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (9832855073/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (5027756857/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-365388237/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (689858263/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (294070787/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1838731029/5000000000) := imul_nn (294070787/1000000000) (1838731029/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-668141587/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (7884131/312500000) := imul_px (-668141587/10000000000) (7884131/312500000) hp5 hs5 (by norm_num)
  have hS5 : (5022847593/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3414487207/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (289586753/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1297917899/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (1112682630390042141/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (112164142773731957/3200000000000000) := imul_nn (1112682630390042141/32000000000000000) (112164142773731957/3200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (1759197/524288) (1906211/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (7159/2048) (73507/524288) (by norm_num) hx6
  have hc6r : (-9865927451/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8801665571/10000000000) := cos_encl2 _ (7159/2048) (isub (-9865927451/10000000000) (-8801665571/10000000000) (imul_py (-9379891679/10000000000) (-9287701343/10000000000) pt27.1 hd6.1 (by norm_num)) (imul_nx (-121508943/2500000000) (121508943/2500000000) pt27.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-191269563/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-423496057/2000000000) := sin_encl2 _ (7159/2048) (iadd (-191269563/400000000) (-423496057/2000000000) (imul_py (-3466645657/10000000000) (-3432573703/10000000000) pt27.2 hd6.1 (by norm_num)) (imul_nx (-657546709/5000000000) (657546709/5000000000) pt27.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-9865927451/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8801665571/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-191269563/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-423496057/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3219538169/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2295890439/10000000000) := imul_px (-3219538169/10000000000) (-2295890439/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1560420097/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-69042369/1250000000) := imul_px (-1560420097/10000000000) (-69042369/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (6826157017/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (11362058389/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (7706355999/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (6213420019/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp39 rp40 h1 h2
  have hx7r : (1208410202562769359/32000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (152267469163647963/4000000000000000) := imul_nn (1208410202562769359/32000000000000000) (152267469163647963/4000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (66797/1048576) (385811/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (221/1024) (159507/1048576) (by norm_num) hx7
  have hc7r : (9329237351/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2018753761/2000000000) := cos_encl2 _ (221/1024) (isub (9329237351/10000000000) (2018753761/2000000000) (imul_nn (301718613/312500000) (488400527/500000000) pt30.1 hd7.1 (by norm_num)) (imul_px (-65151653/2000000000) (65151653/2000000000) pt30.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (157705859/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3627375407/10000000000) := sin_encl2 _ (221/1024) (iadd (157705859/2500000000) (3627375407/10000000000) (imul_nn (2116711019/10000000000) (133842989/625000000) pt30.2 hd7.1 (by norm_num)) (imul_px (-1485887583/10000000000) (1485887583/10000000000) pt30.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (9329237351/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2018753761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (157705859/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3627375407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (2167815597/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2991350377/10000000000) := imul_nn (2167815597/10000000000) (2991350377/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (146583137/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (53749749/500000000) := imul_nn (146583137/10000000000) (53749749/500000000) hp7 hs7 (by norm_num)
  have hS7 : (4496986307/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7176704383/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (61351087/78125000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6750917509/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-168204009/312500000) (-2248493153/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (38099025027/2500000000) (13206482377/500000000) hT hI7 (by norm_num)
  have e3 := icmul (15174709179/10000000000) (20939452639/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (162188280999/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (141410303513/5000000000) := iadd (162188280999/10000000000) (141410303513/5000000000) (iadd (7350678591/500000000) (261881154387/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2181741013/125000000) (56157711797/2000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-1265797033/2500000000) (-61351087/312500000) hM hI7 (by norm_num)
  have f3 := icmul (1026081959/10000000000) (376248243/500000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (42244387741/2500000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (142412832579/5000000000) := isub (42244387741/2500000000) (142412832579/5000000000) (isub (11031407239/625000000) (285851747117/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-140219549/1250000000) (-541953899/10000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (1422314501/5000000000) (21029589297/10000000000) hT hi7 (by norm_num)
  have hY := iadd (172287261/1000000000) (10243817699/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (42069171429/10000000000) (58518291751/10000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-201561559/5000000000) (-4580723/1250000000) hM hi7 (by norm_num)
  have hYI := isub (42105817213/10000000000) (58921414869/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-98041/256) (-385801/1024) hm hsq (by norm_num)
  have hwi := imul_nn (621/128) (313/32) hT h2s (by norm_num)
  have g1 := imul_py (-229121079931/2000000000) (-204185894809/2500000000) hw hr7 (by norm_num)
  have g2 := imul_nn (2844629/40000000) (10514794649/10000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-228978848481/2000000000) (-806228784587/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (10517292857/10000000000) (7314786469/2500000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-411693682947/10000000000) (-55226485193/10000000000) hw hi7 (by norm_num)
  have hZI := isub (1314875561/200000000) (440952828823/10000000000) g3 g4 (by norm_num)
  have hPR2 : (69157384969/5000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (272361209/10000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (140299507553/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (269022194991/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (69157384969/5000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (140299507553/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (5/8) (3/4) (313/16) (4972031/16777216) (69157384969/5000000000) (140299507553/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (77/4) ≤ t) (h4 : t ≤ (313/16)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (77/4) ≤ t ∧ t ≤ (313/16) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp42 rp43 h1 h2
  have hx2r : (26686166451522039/2000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (108477533757770521/8000000000000000) := imul_nn (26686166451522039/2000000000000000) (108477533757770521/8000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (101805/131072) (130259/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (1813/2048) (14227/131072) (by norm_num) hx2
  have hc2r : (340839201/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7171137909/10000000000) := cos_encl2 _ (1813/2048) (isub (340839201/625000000) (7171137909/10000000000) (imul_nn (1573408833/2500000000) (6330929793/10000000000) pt41.1 hd2.1 (by norm_num)) (imul_px (-210052029/2500000000) (210052029/2500000000) pt41.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (7007977441/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2106984551/2500000000) := sin_encl2 _ (1813/2048) (iadd (7007977441/10000000000) (2106984551/2500000000) (imul_nn (7695158061/10000000000) (483797349/625000000) pt41.2 hd2.1 (by norm_num)) (imul_px (-34359031/500000000) (34359031/500000000) pt41.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (340839201/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7171137909/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (7007977441/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2106984551/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (2726712957/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4263985259/10000000000) := imul_nn (2726712957/10000000000) (4263985259/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (700797577/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2505641693/5000000000) := imul_nn (700797577/2000000000) (2505641693/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (12726712957/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14263985259/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (700797577/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2505641693/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp45 rp46 h1 h2
  have hx3r : (42296573113686353/2000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (343865646353396687/16000000000000000) := imul_nn (42296573113686353/2000000000000000) (343865646353396687/16000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (301253/131072) (346299/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5059/2048) (22523/131072) (by norm_num) hx3
  have hc3r : (-1779718149/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6645119061/10000000000) := cos_encl2 _ (5059/2048) (isub (-1779718149/2000000000) (-6645119061/10000000000) (imul_py (-244676663/312500000) (-771405659/1000000000) pt44.1 hd3.1 (by norm_num)) (imul_px (-1068937529/10000000000) (1068937529/10000000000) pt44.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (597923643/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3783038257/5000000000) := sin_encl2 _ (5059/2048) (iadd (597923643/1250000000) (3783038257/5000000000) (imul_nn (6128812113/10000000000) (1244130709/2000000000) pt44.2 hd3.1 (by norm_num)) (imul_nx (-1345422969/10000000000) (1345422969/10000000000) pt44.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1779718149/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6645119061/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (597923643/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3783038257/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1951868047/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1107519381/5000000000) := imul_px (-1951868047/5000000000) (-1107519381/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (797231191/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (414896679/1250000000) := imul_nn (797231191/5000000000) (414896679/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (8822976863/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (12048946497/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5098450267/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4165228409/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp48 rp49 h1 h2
  have hx4r : (53372332903079883/2000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (21695506751540207/800000000000000) := imul_nn (53372332903079883/2000000000000000) (21695506751540207/800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1628849/1048576) (2083151/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3625/2048) (227151/1048576) (by norm_num) hx4
  have hc4r : (-2051256313/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (38158057/2000000000) := cos_encl2 _ (3625/2048) (isub (-2051256313/5000000000) (38158057/2000000000) (imul_py (-494769899/2500000000) (-386528549/2000000000) pt47.1 hd4.1 (by norm_num)) (imul_px (-212343303/1000000000) (212343303/1000000000) pt47.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9143484267/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10230930279/10000000000) := sin_encl2 _ (3625/2048) (iadd (9143484267/10000000000) (10230930279/10000000000) (imul_nn (957220847/1000000000) (2450551519/2500000000) pt47.2 hd4.1 (by norm_num)) (imul_nx (-428724203/10000000000) (428724203/10000000000) pt47.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2051256313/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (38158057/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9143484267/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10230930279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-362614459/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3372729/500000000) := imul_px (-362614459/2500000000) (3372729/500000000) hp4 hc4 (by norm_num)
  have hi4 : (285733747/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (226073847/625000000) := imul_nn (285733747/1250000000) (226073847/625000000) hp4 hs4 (by norm_num)
  have hS4 : (7372519027/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (12116401077/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7384320243/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1194763837/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp51 rp52 h1 h2
  have hx5r : (123926719257353859/4000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (50375406659215187/1600000000000000) := imul_nn (123926719257353859/4000000000000000) (50375406659215187/1600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (6133053/1048576) (6660803/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6247/1024) (263875/1048576) (by norm_num) hx5
  have hc5r : (9065410057/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10290713549/10000000000) := cos_encl2 _ (6247/1024) (isub (9065410057/10000000000) (10290713549/10000000000) (imul_nn (9522373551/10000000000) (1966750011/2000000000) pt50.1 hd5.1 (by norm_num)) (imul_nx (-228481747/5000000000) (228481747/5000000000) pt50.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2145267281/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (179076349/2500000000) := sin_encl2 _ (6247/1024) (iadd (-2145267281/5000000000) (179076349/2500000000) (imul_py (-56745731/312500000) (-879182887/5000000000) pt50.2 hd5.1 (by norm_num)) (imul_px (-247467117/1000000000) (247467117/1000000000) pt50.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (9065410057/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (10290713549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2145267281/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (179076349/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (906540411/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1538821241/5000000000) := imul_nn (906540411/5000000000) (1538821241/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1283169663/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (21422537/1000000000) := imul_px (-1283169663/10000000000) (21422537/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (9185599849/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15194043559/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (305057529/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (608093187/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp54 rp55 h1 h2
  have hx6r : (137965479130488317/4000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (112164142773731957/3200000000000000) := imul_nn (137965479130488317/4000000000000000) (112164142773731957/3200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (12597/4096) (14891/4096) hx6r (by norm_num)
  have hd6 := dtrig _ (859/256) (1147/4096) (by norm_num) hx6
  have hc6r : (-259162893/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1758929359/2000000000) := cos_encl2 _ (859/256) (isub (-259162893/250000000) (-1758929359/2000000000) (imul_py (-9772155591/10000000000) (-2347251731/2500000000) pt53.1 hd6.1 (by norm_num)) (imul_nx (-594360129/10000000000) (594360129/10000000000) pt53.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2429491263/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2178801/31250000) := sin_encl2 _ (859/256) (iadd (-2429491263/5000000000) (2178801/31250000) (imul_py (-1061246333/5000000000) (-101963677/500000000) pt53.2 hd6.1 (by norm_num)) (imul_nx (-136824493/500000000) (136824493/500000000) pt53.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-259162893/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1758929359/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2429491263/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2178801/31250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-135204021/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1465773067/10000000000) := imul_px (-135204021/500000000) (-1465773067/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-633726889/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (90933591/5000000000) := imul_px (-633726889/5000000000) (90933591/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (6481519429/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3432067623/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2416848401/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (6171865461/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp57 rp58 h1 h2
  have hx7r : (149835081477187183/4000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (152267469163647963/4000000000000000) := imul_nn (149835081477187183/4000000000000000) (152267469163647963/4000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 5 (791991/131072) (871753/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (6499/1024) (39881/131072) (by norm_num) hx7
  have hc7r : (2331205979/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10172912313/10000000000) := cos_encl2 _ (6499/1024) (isub (2331205979/2500000000) (10172912313/10000000000) (imul_nn (9517887139/10000000000) (997984909/1000000000) pt56.1 hd7.1 (by norm_num)) (imul_px (-193063223/10000000000) (193063223/10000000000) pt56.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-2431401773/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (229441551/625000000) := sin_encl2 _ (6499/1024) (iadd (-2431401773/10000000000) (229441551/625000000) (imul_nn (302572893/5000000000) (634517257/10000000000) pt56.2 hd7.1 (by norm_num)) (imul_px (-3036547559/10000000000) (3036547559/10000000000) pt56.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2331205979/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (10172912313/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-2431401773/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (229441551/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1332116511/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2363861637/10000000000) := imul_nn (1332116511/10000000000) (2363861637/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-564980529/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (853038837/10000000000) := imul_px (-564980529/10000000000) (853038837/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (390681797/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16092132129/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4268716273/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13196769759/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-4023033033/10000000000) (0) hM hS7 (by norm_num)
  have e2 := imul_nn (16434557651/2000000000) (258161808411/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (9324815577/10000000000) (16547031459/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (87474570799/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (27470883987/1000000000) := iadd (87474570799/10000000000) (27470883987/1000000000) (iadd (39074877611/5000000000) (258161808411/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (30082498369/2000000000) (157401167387/5000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-82479811/250000000) (0) hM hI7 (by norm_num)
  have f3 := icmul (-3954863703/10000000000) (5971271859/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (72220609993/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (322056390917/10000000000) := isub (72220609993/5000000000) (322056390917/10000000000) (isub (30082498369/2000000000) (159050763607/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-59096541/1000000000) (0) hM hr7 (by norm_num)
  have u2 := imul_px (-11052431599/10000000000) (16687572249/10000000000) hT hi7 (by norm_num)
  have hY := iadd (-11643397009/10000000000) (16687572249/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6410810709/2500000000) (23121521637/5000000000) hT hr7 (by norm_num)
  have v2 := imul_nx (-21325971/1000000000) (141245133/10000000000) hM hi7 (by norm_num)
  have hYI := isub (25501997703/10000000000) (5807037873/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-98033/256) (-5929/16) hm hsq (by norm_num)
  have hwi := imul_nn (77/8) (313/16) hT h2s (by norm_num)
  have g1 := imul_py (-452610249727/5000000000) (-493632424607/10000000000) hw hr7 (by norm_num)
  have g2 := imul_px (-11052431599/10000000000) (16687572249/10000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-916272931053/10000000000) (-238472426179/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (6410810709/5000000000) (23121521637/5000000000) hwi hr7 (by norm_num)
  have g4 := imul_nx (-326663891827/10000000000) (5408860957/250000000) hw hi7 (by norm_num)
  have hZI := isub (-101766408431/5000000000) (372906935101/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6822277359/1000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (137426311733/5000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (118790058769/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (156872380171/5000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6822277359/1000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (118790058769/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (3/4) (1) (313/16) (974623/4194304) (6822277359/1000000000) (118790058769/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (313/16) ≤ t) (h4 : t ≤ (1257/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (313/16) ≤ t ∧ t ≤ (1257/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2r : (108477533757485691/8000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (435643002982484169/32000000000000000) := imul_nn (108477533757485691/8000000000000000) (435643002982484169/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1041571/1048576) (1098589/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1045/1024) (28509/1048576) (by norm_num) hx2
  have hc2r : (4995653031/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5461077651/10000000000) := cos_encl2 _ (1045/1024) (isub (4995653031/10000000000) (5461077651/10000000000) (imul_nn (1045479791/2000000000) (5229331727/10000000000) pt59.1 hd2.1 (by norm_num)) (imul_px (-57936481/2500000000) (57936481/2500000000) pt59.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (8378409803/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1733182697/2000000000) := sin_encl2 _ (1045/1024) (iadd (8378409803/10000000000) (1733182697/2000000000) (imul_nn (8520586449/10000000000) (8523736839/10000000000) pt59.2 hd2.1 (by norm_num)) (imul_px (-71088323/5000000000) (71088323/5000000000) pt59.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (4995653031/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (5461077651/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (8378409803/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1733182697/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (3239279433/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3861565951/10000000000) := imul_nn (3239279433/10000000000) (3861565951/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (679090661/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1531931909/2500000000) := imul_nn (679090661/1250000000) (1531931909/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (13239279433/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (13861565951/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (679090661/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1531931909/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp19 rp20 h1 h2
  have hx3r : (171932823176413357/8000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1380955646856931743/64000000000000000) := imul_nn (171932823176413357/8000000000000000) (1380955646856931743/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (173149/65536) (178787/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5499/2048) (2819/65536) (by norm_num) hx3
  have hc3r : (-1833096649/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1755585833/2000000000) := cos_encl2 _ (5499/2048) (isub (-1833096649/2000000000) (-1755585833/2000000000) (imul_py (-89758581/100000000) (-896755431/1000000000) pt60.1 hd3.1 (by norm_num)) (imul_px (-37925029/2000000000) (37925029/2000000000) pt60.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (200911361/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4794490109/10000000000) := sin_encl2 _ (5499/2048) (iadd (200911361/500000000) (4794490109/10000000000) (imul_nn (880863901/2000000000) (4305076/9765625) pt60.2 hd3.1 (by norm_num)) (imul_nx (-77218457/2000000000) (77218457/2000000000) pt60.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1833096649/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1755585833/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (200911361/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4794490109/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5291695763/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4417648269/10000000000) := imul_px (-5291695763/10000000000) (-4417648269/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (252780499/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2768100963/10000000000) := imul_nn (252780499/1250000000) (2768100963/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (794758367/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4721958841/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (23296779/31250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8895828599/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp22 rp23 h1 h2
  have hx4r : (216955067515116927/8000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (87128600596441023/3200000000000000) := imul_nn (216955067515116927/8000000000000000) (87128600596441023/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1041571/524288) (1098589/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1045/512) (28509/524288) (by norm_num) hx4
  have hc4r : (-313473029/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2019684509/5000000000) := cos_encl2 _ (1045/512) (isub (-313473029/625000000) (-2019684509/5000000000) (imul_py (-4530817939/10000000000) (-4524119543/10000000000) pt61.1 hd4.1 (by norm_num)) (imul_px (-19390021/400000000) (19390021/400000000) pt61.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (8655139467/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4580529991/5000000000) := sin_encl2 _ (1045/512) (iadd (8655139467/10000000000) (4580529991/5000000000) (imul_nn (139086093/156250000) (8914689497/10000000000) pt61.2 hd4.1 (by norm_num)) (imul_nx (-49274097/2000000000) (49274097/2000000000) pt61.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-313473029/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2019684509/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (8655139467/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4580529991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-250778483/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-849172443/5000000000) := imul_px (-250778483/1000000000) (-849172443/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (3639036639/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1145132771/2500000000) := imul_nn (3639036639/10000000000) (1145132771/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (135994971/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1936393199/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11094005919/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13476359683/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp25 rp26 h1 h2
  have hx5r : (503754066591581271/16000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (202306345593078243/6400000000000000) := imul_nn (503754066591581271/16000000000000000) (202306345593078243/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (17891/262144) (50973/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (269/2048) (16541/262144) (by norm_num) hx5
  have hc5r : (981148619/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998251873/5000000000) := cos_encl2 _ (269/2048) (isub (981148619/1000000000) (4998251873/5000000000) (imul_nn (395765081/400000000) (9913862911/10000000000) pt62.1 hd5.1 (by norm_num)) (imul_px (-16528167/2000000000) (16528167/2000000000) pt62.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (681541897/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (193525701/1000000000) := sin_encl2 _ (269/2048) (iadd (681541897/10000000000) (193525701/1000000000) (imul_nn (163386977/1250000000) (1309703091/10000000000) pt62.2 hd5.1 (by norm_num)) (imul_px (-625553919/10000000000) (625553919/10000000000) pt62.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (981148619/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4998251873/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (681541897/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (193525701/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (112131699/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (4470574117/10000000000) := imul_nn (112131699/312500000) (4470574117/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (194727/7812500) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (432736791/5000000000) := imul_nn (194727/7812500) (432736791/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1128501651/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (12216146913/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (11343256479/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2868366653/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp28 rp29 h1 h2
  have hx6r : (560820713868088873/16000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (450448330564156773/12800000000000000) := imul_nn (560820713868088873/16000000000000000) (450448330564156773/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (952989/262144) (989795/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (7589/2048) (18403/262144) (by norm_num) hx6
  have hc6r : (-4413319753/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1611057503/2000000000) := cos_encl2 _ (7589/2048) (isub (-4413319753/5000000000) (-1611057503/2000000000) (imul_py (-8451376247/10000000000) (-4215275387/5000000000) pt63.1 hd6.1 (by norm_num)) (imul_nx (-375263259/10000000000) (375263259/10000000000) pt63.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-371174389/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4739013233/10000000000) := sin_encl2 _ (7589/2048) (iadd (-371174389/625000000) (-4739013233/10000000000) (imul_py (-213819511/400000000) (-2666157841/5000000000) pt63.2 hd6.1 (by norm_num)) (imul_nx (-593302449/10000000000) (593302449/10000000000) pt63.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-4413319753/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1611057503/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-371174389/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4739013233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3603461673/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2628671461/10000000000) := imul_px (-3603461673/10000000000) (-2628671461/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2424501753/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1546476003/10000000000) := imul_px (-2424501753/10000000000) (-1546476003/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1084910307/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2396868863/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4459377363/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (6397678631/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp31 rp32 h1 h2
  have hx7r : (609069876654020627/16000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (611502264340912107/16000000000000000) := imul_nn (609069876654020627/16000000000000000) (611502264340912107/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (385615/1048576) (545201/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (909/2048) (79793/1048576) (by norm_num) hx7
  have hc7r : (867814119/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1871566567/2000000000) := cos_encl2 _ (909/2048) (isub (867814119/1000000000) (1871566567/2000000000) (imul_nn (900491301/1000000000) (1806212203/2000000000) pt64.1 hd7.1 (by norm_num)) (imul_px (-16338591/500000000) (16338591/500000000) pt64.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1797254609/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4981407219/10000000000) := sin_encl2 _ (909/2048) (iadd (1797254609/5000000000) (4981407219/10000000000) (imul_nn (4281741667/10000000000) (429417477/1000000000) pt64.2 hd7.1 (by norm_num)) (imul_px (-687232449/10000000000) (687232449/10000000000) pt64.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (867814119/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1871566567/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1797254609/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4981407219/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (642954463/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (3536929693/10000000000) := imul_nn (642954463/2500000000) (3536929693/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1065253811/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (941397833/5000000000) := imul_nn (1065253811/10000000000) (941397833/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (7996369387/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2624881029/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (9984008537/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (458692279/312500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp34 rp35 h1 h2
  have hx8r : (650865202545496013/16000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2613858017892673839/64000000000000000) := imul_nn (650865202545496013/16000000000000000) (2613858017892673839/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (3124381/1048576) (3295075/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6269/2048) (85347/1048576) (by norm_num) hx8
  have hc8r : (-156766679/156250000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-197381113/200000000) := cos_encl2 _ (6269/2048) (isub (-156766679/156250000) (-197381113/200000000) (imul_py (-1245946249/1250000000) (-4967276557/5000000000) pt65.1 hd8.1 (by norm_num)) (imul_px (-8187183/1250000000) (8187183/1250000000) pt65.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2313601/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (323199359/2000000000) := sin_encl2 _ (6269/2048) (iadd (-2313601/2500000000) (323199359/2000000000) (imul_nn (25063701/312500000) (804703959/10000000000) pt65.2 hd8.1 (by norm_num)) (imul_nx (-202823209/2500000000) (202823209/2500000000) pt65.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-156766679/156250000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-197381113/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2313601/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (323199359/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-886806613/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1345284321/5000000000) := imul_px (-886806613/2500000000) (-1345284321/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-408991/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (285670689/5000000000) := imul_px (-408991/1250000000) (285670689/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (889828587/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10433836503/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (9980736609/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7624747153/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1304229563/2500000000) (-8342143/50000000) hM hS8 (by norm_num)
  have e2 := imul_nn (195248159913/10000000000) (2339918743/78125000) hT hI8 (by norm_num)
  have e3 := icmul (-886806613/312500000) (-1345284321/625000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (32330686009/2000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (34539577671/1250000000) := iadd (32330686009/2000000000) (34539577671/1250000000) (iadd (190031241661/10000000000) (37230146313/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17407271733/2000000000) (204927070067/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-7624747153/10000000000) (-935694057/2500000000) hM hI8 (by norm_num)
  have f3 := icmul (-408991/156250000) (285670689/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (86208403869/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (53144498161/2500000000) := isub (86208403869/10000000000) (53144498161/2500000000) (isub (90779134893/10000000000) (10627590861/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (25224081/250000000) (886806613/5000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-64262711/10000000000) (11221501753/10000000000) hT hi8 (by norm_num)
  have hY := iadd (944700529/10000000000) (12995114979/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-34834872267/5000000000) (-52634249059/10000000000) hT hr8 (by norm_num)
  have v2 := imul_nx (-285670689/10000000000) (408991/2500000000) hM hi8 (by norm_num)
  have hYI := isub (-34835690249/5000000000) (-5234857837/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-3860666503907/10000000000) (-98017/256) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1257/256) hT h2s (by norm_num)
  have g1 := imul_nx (1030161978839/10000000000) (1369465834501/10000000000) hw hr8 (by norm_num)
  have g2 := imul_px (-8032839/5000000000) (2805375439/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (1030145913161/10000000000) (68613560497/500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-8708718067/5000000000) (0) hwi hr8 (by norm_num)
  have g4 := imul_nx (-44115170407/2000000000) (315795571/2500000000) hw hi8 (by norm_num)
  have hZI := isub (-9340309209/5000000000) (44115170407/2000000000) g3 g4 (by norm_num)
  have hPR2 : (3317731183/200000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (2321110103/80000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (56094051639/5000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (249711348019/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3317731183/200000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (56094051639/5000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (1/2) (5/8) (1257/64) (1482911/4194304) (3317731183/200000000) (56094051639/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1257/64) ≤ t) (h4 : t ≤ (631/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1257/64) ≤ t ∧ t ≤ (631/32) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2r : (435643002981340299/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (218687935466943127/16000000000000000) := imul_nn (435643002981340299/32000000000000000) (218687935466943127/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1098353/1048576) (1155471/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2201/2048) (28559/1048576) (by norm_num) hx2
  have hc2r : (2259303319/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999426223/10000000000) := cos_encl2 _ (2201/2048) (isub (2259303319/5000000000) (4999426223/10000000000) (imul_nn (1189533427/2500000000) (4759899153/10000000000) pt66.1 hd2.1 (by norm_num)) (imul_px (-23952707/1000000000) (23952707/1000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (8661604961/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4462073961/5000000000) := sin_encl2 _ (2201/2048) (iadd (8661604961/10000000000) (4462073961/5000000000) (imul_nn (4395622751/5000000000) (8794507381/10000000000) pt66.2 hd2.1 (by norm_num)) (imul_px (-129640541/10000000000) (129640541/10000000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (2259303319/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4999426223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (8661604961/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4462073961/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (366244149/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1767564509/5000000000) := imul_nn (366244149/1250000000) (1767564509/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1123270917/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (6310327/10000000) := imul_nn (1123270917/2000000000) (6310327/10000000) hp2 hs2 (by norm_num)
  have hS2 : (1616244149/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6767564509/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1123270917/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (6310327/10000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp19 rp20 h1 h2
  have hx3r : (690477823427321373/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (693224354150138369/32000000000000000) := imul_nn (690477823427321373/32000000000000000) (693224354150138369/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2860383/1048576) (2950817/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5675/2048) (45217/1048576) (by norm_num) hx3
  have hc3r : (-473864561/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156271413/10000000000) := cos_encl2 _ (5675/2048) (isub (-473864561/500000000) (-9156271413/10000000000) (imul_py (-1864222909/2000000000) (-1164056011/1250000000) pt67.1 hd3.1 (by norm_num)) (imul_px (-6247067/400000000) (6247067/400000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3216400397/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4023663387/10000000000) := sin_encl2 _ (5675/2048) (iadd (3216400397/10000000000) (4023663387/10000000000) (imul_nn (3618348217/10000000000) (3621715567/10000000000) pt67.2 hd3.1 (by norm_num)) (imul_nx (-20097391/500000000) (20097391/500000000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-473864561/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9156271413/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3216400397/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4023663387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2735859117/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-576006963/1250000000) := imul_px (-2735859117/5000000000) (-576006963/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1618710447/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1161531909/5000000000) := imul_nn (1618710447/10000000000) (1161531909/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (3729117479/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4463536657/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (904383129/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4316695409/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp22 rp23 h1 h2
  have hx4r : (871286005963265103/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (43737587093360609/1600000000000000) := imul_nn (871286005963265103/32000000000000000) (43737587093360609/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1098171/524288) (1155141/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (4401/2048) (28485/524288) (by norm_num) hx4
  have hc4r : (-5919596593/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5001504871/10000000000) := cos_encl2 _ (4401/2048) (isub (-5919596593/10000000000) (-5001504871/10000000000) (imul_py (-43716667/80000000) (-5456518089/10000000000) pt68.1 hd4.1 (by norm_num)) (imul_px (-227506609/5000000000) (227506609/5000000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4032803473/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (346870329/400000000) := sin_encl2 _ (4401/2048) (iadd (4032803473/5000000000) (346870329/400000000) (imul_nn (4181251137/5000000000) (8374862897/10000000000) pt68.2 hd4.1 (by norm_num)) (imul_nx (-9277979/312500000) (9277979/312500000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-5919596593/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-5001504871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4032803473/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (346870329/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-2959799003/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-525718261/2500000000) := imul_px (-2959799003/10000000000) (-525718261/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (3391168831/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4335880147/10000000000) := imul_nn (3391168831/10000000000) (4335880147/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (899687191/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (682420027/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (10626233863/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2593854193/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp25 rp26 h1 h2
  have hx5r : (2023063455928490919/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (101555532274647869/3200000000000000) := imul_nn (2023063455928490919/64000000000000000) (101555532274647869/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (203881/1048576) (335767/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (527/2048) (65943/1048576) (by norm_num) hx5
  have hc5r : (9491574163/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4915395257/5000000000) := cos_encl2 _ (527/2048) (isub (9491574163/10000000000) (4915395257/5000000000) (imul_nn (4825810293/5000000000) (9670744091/10000000000) pt69.1 hd5.1 (by norm_num)) (imul_px (-160046423/10000000000) (160046423/10000000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1931730191/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1576556513/5000000000) := sin_encl2 _ (527/2048) (iadd (1931730191/10000000000) (1576556513/5000000000) (imul_nn (317488169/1250000000) (508987573/2000000000) pt69.2 hd5.1 (by norm_num)) (imul_px (-608175161/10000000000) (608175161/10000000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (9491574163/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4915395257/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1931730191/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1576556513/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (3471217523/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2198232439/5000000000) := imul_nn (3471217523/10000000000) (2198232439/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (28258561/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1410115561/10000000000) := imul_nn (28258561/400000000) (1410115561/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3984826739/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2805166287/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (354146809/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (7189693263/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp28 rp29 h1 h2
  have hx6r : (2252241652818491097/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (226120045016692859/6400000000000000) := imul_nn (2252241652818491097/64000000000000000) (226120045016692859/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (3958471/1048576) (4105529/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (7875/2048) (73529/1048576) (by norm_num) hx6
  have hc6r : (-8078719633/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3576303693/5000000000) := cos_encl2 _ (7875/2048) (isub (-8078719633/10000000000) (-3576303693/5000000000) (imul_py (-47656481/62500000) (-7606290059/10000000000) pt70.1 hd6.1 (by norm_num)) (imul_nx (-453682673/10000000000) (453682673/10000000000) pt70.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-109445733/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5919243533/10000000000) := sin_encl2 _ (7875/2048) (iadd (-109445733/156250000) (-5919243533/10000000000) (imul_py (-6469838589/10000000000) (-403370741/625000000) pt70.2 hd6.1 (by norm_num)) (imul_nx (-534688323/10000000000) (534688323/10000000000) pt70.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-8078719633/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3576303693/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-109445733/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5919243533/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3298124563/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-291762629/1250000000) := imul_px (-3298124563/10000000000) (-291762629/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-2859587077/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-241452377/1250000000) := imul_px (-2859587077/10000000000) (-241452377/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (934305783/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2221641029/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (8473110811/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1244776751/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp31 rp32 h1 h2
  have hx7r : (2446009057361354403/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (306967326013616181/8000000000000000) := imul_nn (2446009057361354403/64000000000000000) (306967326013616181/8000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (272417/524288) (352223/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (305/512) (39903/524288) (by norm_num) hx7
  have hc7r : (1956631861/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4352291083/5000000000) := cos_encl2 _ (305/512) (isub (1956631861/2500000000) (4352291083/5000000000) (imul_nn (1650713549/2000000000) (1655508373/2000000000) pt71.1 hd7.1 (by norm_num)) (imul_px (-427040301/10000000000) (427040301/10000000000) pt71.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4964663411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1248180791/2000000000) := sin_encl2 _ (305/512) (iadd (4964663411/10000000000) (1248180791/2000000000) (imul_nn (5594658287/10000000000) (5610909079/10000000000) pt71.2 hd7.1 (by norm_num)) (imul_px (-157498719/2500000000) (157498719/2500000000) pt71.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1956631861/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (4352291083/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4964663411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1248180791/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1159718571/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (658004811/2000000000) := imul_nn (1159718571/5000000000) (658004811/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1471307013/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1179420433/5000000000) := imul_nn (1471307013/10000000000) (1179420433/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (6990966057/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12176588171/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (310763057/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1850826047/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp34 rp35 h1 h2
  have hx8r : (2613858017890378557/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1312127612800538737/32000000000000000) := imul_nn (2613858017890378557/64000000000000000) (1312127612800538737/32000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (1647513/524288) (1732711/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3301/1024) (42599/524288) (by norm_num) hx8
  have hc8r : (-10032949751/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9866884393/10000000000) := cos_encl2 _ (3301/1024) (isub (-10032949751/10000000000) (-9866884393/10000000000) (imul_py (-9966365933/10000000000) (-9933468211/10000000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-33291909/5000000000) (33291909/5000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-20365753/125000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6997957/10000000000) := sin_encl2 _ (3301/1024) (iadd (-20365753/125000000) (-6997957/10000000000) (imul_py (-409740801/5000000000) (-163355319/2000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-404889319/5000000000) (404889319/5000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10032949751/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9866884393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-20365753/125000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6997957/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3547184837/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2689976699/10000000000) := imul_px (-3547184837/10000000000) (-2689976699/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-115206143/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-190783/1000000000) := imul_px (-115206143/2000000000) (-190783/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (172189061/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (592913217/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (9368387109/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7402350273/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp37 rp38 h1 h2
  have hx9r : (690477823427612997/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1386448708299717041/32000000000000000) := imul_nn (690477823427612997/16000000000000000) (1386448708299717041/32000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 6 (715075/131072) (737597/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (11349/2048) (11261/131072) (by norm_num) hx9
  have hc9r : (6765747393/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7953715463/10000000000) := cos_encl2 _ (11349/2048) (isub (6765747393/10000000000) (7953715463/10000000000) (imul_nn (1469225037/2000000000) (7373337671/10000000000) pt73.1 hd9.1 (by norm_num)) (imul_nx (-9068403/156250000) (9068403/156250000) pt73.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7388763641/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1219375457/2000000000) := sin_encl2 _ (11349/2048) (iadd (-7388763641/10000000000) (-1219375457/2000000000) (imul_py (-6755286197/10000000000) (-6730354729/10000000000) pt73.2 hd9.1 (by norm_num)) (imul_px (-158369361/2500000000) (158369361/2500000000) pt73.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6765747393/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7953715463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7388763641/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1219375457/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (856808953/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (331404969/1250000000) := imul_nn (856808953/5000000000) (331404969/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-2462922389/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-386051883/2500000000) := imul_px (-2462922389/10000000000) (-386051883/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (2578699563/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1517231403/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (86318309/125000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6630246507/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-1517231403/2500000000) (-60438271/312500000) hM hS9 (by norm_num)
  have e2 := imul_nn (16953455377/1250000000) (13074017331/500000000) hT hI9 (by norm_num)
  have e3 := icmul (7711280577/5000000000) (2982644721/1250000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (72490639279/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (70851869929/2500000000) := iadd (72490639279/5000000000) (70851869929/2500000000) (iadd (32389679351/2500000000) (64886580487/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (101294542209/10000000000) (3739738341/156250000) hT hS9 (by norm_num)
  have f2 := imul_py (-6630246507/10000000000) (-258954927/1000000000) hM hI9 (by norm_num)
  have f3 := icmul (-22166301501/10000000000) (-3474466947/2500000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (117781959267/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (33517475229/1250000000) := isub (117781959267/10000000000) (33517475229/1250000000) (isub (103884091479/10000000000) (245973500331/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-331404969/2500000000) (-321303357/5000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-48565750859/10000000000) (-15164600529/5000000000) hT hi9 (by norm_num)
  have hY := iadd (-9978274147/2000000000) (-7742951943/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6731305337/2000000000) (2613956693/500000000) hT hr9 (by norm_num)
  have v2 := imul_nx (9048091/156250000) (246292239/2000000000) hM hi9 (by norm_num)
  have hYI := isub (3242506549/1000000000) (12925014009/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-398481/1024) (-1929708251953/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (631/128) hT h2s (by norm_num)
  have g1 := imul_py (-51585384161/500000000) (-33067826139/500000000) hw hr9 (by norm_num)
  have g2 := imul_px (-2428287543/2000000000) (0) hwi hi9 (by norm_num)
  have hZ := iadd (-208769824187/2000000000) (-33067826139/500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (2613956693/2000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (119194800689/2000000000) (47921278149/500000000) hw hi9 (by norm_num)
  have hZI := isub (-47921278149/500000000) (-29145210999/500000000) g3 g4 (by norm_num)
  have hPR2 : (30160382561/2000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (302229493577/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (32444383/3906250) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (246530007791/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (30160382561/2000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (32444383/3906250)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (1/2) (5/8) (631/32) (699051/2097152) (30160382561/2000000000) (32444383/3906250) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (313/16) ≤ t) (h4 : t ≤ (631/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (313/16) ≤ t ∧ t ≤ (631/32) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (108477533757485691/8000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (218687935466943127/16000000000000000) := imul_nn (108477533757485691/8000000000000000) (218687935466943127/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1041339/1048576) (1155141/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2145/2048) (56901/1048576) (by norm_num) hx2
  have hc2r : (565151401/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2734279253/5000000000) := cos_encl2 _ (2145/2048) (isub (565151401/1250000000) (2734279253/5000000000) (imul_nn (4991205047/10000000000) (4998564667/10000000000) pt74.1 hd2.1 (by norm_num)) (imul_px (-469993839/10000000000) (469993839/10000000000) pt74.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (8377083231/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4466164897/5000000000) := sin_encl2 _ (2145/2048) (iadd (8377083231/10000000000) (4466164897/5000000000) (imul_nn (1729666091/2000000000) (866108257/1000000000) pt74.2 hd2.1 (by norm_num)) (imul_px (-33905903/1250000000) (33905903/1250000000) pt74.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (565151401/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2734279253/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (8377083231/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4466164897/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (2688327643/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3545922251/10000000000) := imul_nn (2688327643/10000000000) (3545922251/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1245260583/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5791900541/10000000000) := imul_nn (1245260583/2500000000) (5791900541/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (12688327643/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (13545922251/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1245260583/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5791900541/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (171932823176413357/8000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (693224354150138369/32000000000000000) := imul_nn (171932823176413357/8000000000000000) (693224354150138369/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (173149/65536) (184419/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5587/2048) (5635/65536) (by norm_num) hx3
  have hc3r : (-9502484987/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4388771223/5000000000) := cos_encl2 _ (5587/2048) (isub (-9502484987/10000000000) (-4388771223/5000000000) (imul_py (-1144617289/1250000000) (-9123089121/10000000000) pt75.1 hd3.1 (by norm_num)) (imul_px (-13821867/400000000) (13821867/400000000) pt75.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3216566899/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2403054817/5000000000) := sin_encl2 _ (5587/2048) (iadd (3216566899/10000000000) (2403054817/5000000000) (imul_nn (4003910457/10000000000) (1004691519/2500000000) pt75.2 hd3.1 (by norm_num)) (imul_nx (-393671779/5000000000) (393671779/5000000000) pt75.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9502484987/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4388771223/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3216566899/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2403054817/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-597787081/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1925315309/5000000000) := imul_px (-597787081/1250000000) (-1925315309/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1411079589/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (6046903/25000000) := imul_nn (1411079589/10000000000) (6046903/25000000) hp3 hs3 (by norm_num)
  have hS3 : (1581206199/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9695291633/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6392121921/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8210661741/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (216955067515116927/8000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (43737587093360609/1600000000000000) := imul_nn (216955067515116927/8000000000000000) (43737587093360609/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1041339/524288) (1155141/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2145/1024) (56901/524288) (by norm_num) hx4
  have hc4r : (-2971294047/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-504211073/1250000000) := cos_encl2 _ (2145/1024) (isub (-2971294047/5000000000) (-504211073/1250000000) (imul_py (-1000574051/2000000000) (-4973406423/10000000000) pt76.1 hd4.1 (by norm_num)) (imul_px (-939717839/10000000000) (939717839/10000000000) pt76.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (8064640719/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4600778997/5000000000) := sin_encl2 _ (2145/1024) (iadd (8064640719/10000000000) (4600778997/5000000000) (imul_nn (8607602451/10000000000) (4329298131/5000000000) pt76.2 hd4.1 (by norm_num)) (imul_nx (-135740433/2500000000) (135740433/2500000000) pt76.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2971294047/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-504211073/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (8064640719/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4600778997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-624637859/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1426123649/10000000000) := imul_px (-624637859/2500000000) (-1426123649/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2851279819/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (773755999/2000000000) := imul_nn (2851279819/10000000000) (773755999/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (5407479559/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (516822999/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (462170087/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1509930217/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (503754066591581271/16000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (101555532274647869/3200000000000000) := imul_nn (503754066591581271/16000000000000000) (101555532274647869/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (35907/524288) (167869/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (199/1024) (65981/524288) (by norm_num) hx5
  have hc5r : (237275737/250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1256849267/1250000000) := cos_encl2 _ (199/1024) (isub (237275737/250000000) (1256849267/1250000000) (imul_nn (608378897/625000000) (613235079/625000000) pt77.1 hd5.1 (by norm_num)) (imul_px (-30379109/1250000000) (30379109/1250000000) pt77.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (68105937/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1582974121/5000000000) := sin_encl2 _ (199/1024) (iadd (68105937/1000000000) (1582974121/5000000000) (imul_nn (957928729/5000000000) (965575077/5000000000) pt77.2 hd5.1 (by norm_num)) (imul_px (-154349761/1250000000) (154349761/1250000000) pt77.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (237275737/250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1256849267/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (68105937/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1582974121/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (354809779/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (3677198897/10000000000) := imul_nn (354809779/1250000000) (3677198897/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (101842071/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (578918933/5000000000) := imul_nn (101842071/5000000000) (578918933/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (8245957791/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (11946366881/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4723542941/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (6618639801/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (560820713868088873/16000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (226120045016692859/6400000000000000) := imul_nn (560820713868088873/16000000000000000) (226120045016692859/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (952989/262144) (1026403/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (1933/512) (36707/262144) (by norm_num) hx6
  have hc6r : (-2221772237/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-714959739/1000000000) := cos_encl2 _ (1933/512) (isub (-2221772237/2500000000) (-714959739/1000000000) (imul_py (-8057841311/10000000000) (-7978845027/10000000000) pt78.1 hd6.1 (by norm_num)) (imul_nx (-829247637/10000000000) (829247637/10000000000) pt78.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7050401703/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-118393187/250000000) := sin_encl2 _ (1933/512) (iadd (-7050401703/10000000000) (-118393187/250000000) (imul_py (-5922093669/10000000000) (-2932017757/5000000000) pt78.2 hd6.1 (by norm_num)) (imul_nx (-564154017/5000000000) (564154017/5000000000) pt78.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-2221772237/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-714959739/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7050401703/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-118393187/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1450057393/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-466238241/2500000000) := imul_px (-1450057393/5000000000) (-466238241/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-2300750487/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-617650793/5000000000) := imul_px (-2300750487/10000000000) (-617650793/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1069168601/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (10081413917/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1429267079/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (375061813/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp39 rp40 h1 h2
  have hx7r : (609069876654020627/16000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (306967326013616181/8000000000000000) := imul_nn (609069876654020627/16000000000000000) (306967326013616181/8000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (385615/1048576) (704945/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1065/2048) (159665/1048576) (by norm_num) hx7
  have hc7r : (391043687/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4717356021/5000000000) := cos_encl2 _ (1065/2048) (isub (391043687/500000000) (4717356021/5000000000) (imul_nn (8577491033/10000000000) (8678094749/10000000000) pt79.1 hd7.1 (by norm_num)) (imul_px (-756617293/10000000000) (756617293/10000000000) pt79.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (358996673/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6290370561/10000000000) := sin_encl2 _ (1065/2048) (iadd (358996673/1000000000) (6290370561/10000000000) (imul_nn (4911366417/10000000000) (2484485437/5000000000) pt79.2 hd7.1 (by norm_num)) (imul_px (-1321399687/10000000000) (1321399687/10000000000) pt79.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (391043687/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (4717356021/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (358996673/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (6290370561/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1817320263/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1398017429/5000000000) := imul_nn (1817320263/10000000000) (1398017429/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (834193147/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1864189949/10000000000) := imul_nn (834193147/10000000000) (1864189949/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1790790817/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (515097951/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3990264271/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2773233593/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-4829043291/10000000000) (-1790790817/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (78059544801/5000000000) (6835587489/250000000) hT hI7 (by norm_num)
  have e3 := icmul (12721241841/10000000000) (9786122003/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (20501411019/1250000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (291204952749/10000000000) := iadd (20501411019/1250000000) (291204952749/10000000000) (iadd (151290046311/10000000000) (271632708743/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14012938143/1000000000) (253927193033/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-5199812987/10000000000) (-399026427/2000000000) hM hI7 (by norm_num)
  have f3 := icmul (5839352029/10000000000) (13049329643/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (64537591961/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (253287653991/10000000000) := isub (64537591961/5000000000) (253287653991/10000000000) (isub (28424902713/2000000000) (12956350301/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-65532067/625000000) (-90866013/2000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (8159451719/5000000000) (36759495557/10000000000) hT hi7 (by norm_num)
  have hY := iadd (7635195183/5000000000) (9076291373/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (8887831911/2500000000) (55134312357/10000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-699071231/10000000000) (-104274143/5000000000) hM hi7 (by norm_num)
  have hYI := isub (3575987593/1000000000) (13958345897/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-398449/1024) (-98009/256) hm hsq (by norm_num)
  have hwi := imul_nn (313/64) (631/64) hT h2s (by norm_num)
  have g1 := imul_py (-543983053289/5000000000) (-139151360669/2000000000) hw hr7 (by norm_num)
  have g2 := imul_nn (4079725859/10000000000) (18379747779/10000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-1083886380719/10000000000) (-338688527783/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (8887831911/10000000000) (27567156179/10000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-145075121287/2000000000) (-79842222797/2500000000) hw hi7 (by norm_num)
  have hZI := isub (328256723099/10000000000) (376471381307/5000000000) g3 g4 (by norm_num)
  have hPR2 : (132955296111/10000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (55101149/2000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5253315513/500000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (244371320343/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (132955296111/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5253315513/500000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (5/8) (3/4) (631/32) (4972031/16777216) (132955296111/10000000000) (5253315513/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (631/32) ≤ t) (h4 : t ≤ (1267/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (631/32) ≤ t ∧ t ≤ (1267/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2r : (218687935466368917/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (439108738885288339/32000000000000000) := imul_nn (218687935466368917/16000000000000000) (439108738885288339/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (18049/16384) (18943/16384) hx2r (by norm_num)
  have hd2 := dtrig _ (289/256) (447/16384) (by norm_num) hx2
  have hc2r : (1007068801/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1130777067/2500000000) := cos_encl2 _ (289/256) (isub (1007068801/2500000000) (1130777067/2500000000) (imul_nn (2137447969/5000000000) (2138243767/5000000000) pt80.1 hd2.1 (by norm_num)) (imul_px (-123310367/5000000000) (123310367/5000000000) pt80.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (8919411461/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2289031021/2500000000) := sin_encl2 _ (289/256) (iadd (8919411461/10000000000) (2289031021/2500000000) (imul_nn (9036085651/10000000000) (4519724947/5000000000) pt80.2 hd2.1 (by norm_num)) (imul_px (-11667419/1000000000) (11667419/1000000000) pt80.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (1007068801/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1130777067/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (8919411461/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2289031021/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (2612012671/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3198321283/10000000000) := imul_nn (2612012671/10000000000) (3198321283/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5783521377/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1618589739/2500000000) := imul_nn (5783521377/10000000000) (1618589739/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (12612012671/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (13198321283/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5783521377/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1618589739/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp19 rp20 h1 h2
  have hx3r : (346612177074494659/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1391941769743621733/64000000000000000) := imul_nn (346612177074494659/16000000000000000) (1391941769743621733/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2950013/1048576) (3040387/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2925/1024) (45187/1048576) (by norm_num) hx3
  have hc3r : (-9717424191/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-591629359/625000000) := cos_encl2 _ (2925/1024) (isub (-9717424191/10000000000) (-591629359/625000000) (imul_py (-4798101081/5000000000) (-9587291773/10000000000) pt81.1 hd3.1 (by norm_num)) (imul_px (-121222029/10000000000) (121222029/10000000000) pt81.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (599210207/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3226524137/10000000000) := sin_encl2 _ (2925/1024) (iadd (599210207/2500000000) (3226524137/10000000000) (imul_nn (1405188253/5000000000) (2812988459/10000000000) pt81.2 hd3.1 (by norm_num)) (imul_nx (-206767839/5000000000) (206767839/5000000000) pt81.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9717424191/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-591629359/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (599210207/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3226524137/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-561035911/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4763967199/10000000000) := imul_px (-561035911/1000000000) (-4763967199/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1206252583/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1862835123/10000000000) := imul_nn (1206252583/10000000000) (1862835123/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (7001653561/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2108588521/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (174744349/250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8337194079/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp22 rp23 h1 h2
  have hx4r : (437375870933031249/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (87821747777001413/3200000000000000) := imul_nn (437375870933031249/16000000000000000) (87821747777001413/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2310105/1048576) (2423847/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (4623/2048) (56871/1048576) (by norm_num) hx4
  have hc4r : (-6758047349/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2954869983/5000000000) := cos_encl2 _ (4623/2048) (isub (-6758047349/10000000000) (-2954869983/5000000000) (imul_py (-6338555013/10000000000) (-3164616151/5000000000) pt82.1 hd4.1 (by norm_num)) (imul_px (-26218271/625000000) (26218271/625000000) pt82.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (7379358513/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4039147679/5000000000) := sin_encl2 _ (4623/2048) (iadd (7379358513/10000000000) (4039147679/5000000000) (imul_nn (1544627799/2000000000) (1933628719/2500000000) pt82.2 hd4.1 (by norm_num)) (imul_nx (-171890241/5000000000) (171890241/5000000000) pt82.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-6758047349/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2954869983/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (7379358513/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4039147679/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-3379024481/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-621184683/2500000000) := imul_px (-3379024481/10000000000) (-621184683/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1551318503/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4039148643/10000000000) := imul_nn (1551318503/5000000000) (4039148643/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (90565727/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (743701919/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5046205483/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6188171361/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp25 rp26 h1 h2
  have hx5r : (1015555322745328377/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (203915783505513233/6400000000000000) := imul_nn (1015555322745328377/32000000000000000) (203915783505513233/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (335233/1048576) (467583/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (49/128) (66175/1048576) (by norm_num) hx5
  have hc5r : (9021971857/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1188988823/1250000000) := cos_encl2 _ (49/128) (isub (9021971857/10000000000) (1188988823/1250000000) (imul_nn (9257704939/10000000000) (4638088751/5000000000) pt83.1 hd5.1 (by norm_num)) (imul_px (-117866541/5000000000) (117866541/5000000000) pt83.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1571228109/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (216036133/500000000) := sin_encl2 _ (49/128) (iadd (1571228109/5000000000) (216036133/500000000) (imul_nn (745574039/2000000000) (3735308683/10000000000) pt83.2 hd5.1 (by norm_num)) (imul_px (-585413977/10000000000) (585413977/10000000000) pt83.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (9021971857/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1188988823/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1571228109/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (216036133/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (659895319/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (4253857383/10000000000) := imul_nn (659895319/2000000000) (4253857383/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (14365569/125000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (966143333/5000000000) := imul_nn (14365569/125000000) (966143333/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (276884227/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2040694547/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5620828243/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3577157347/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp28 rp29 h1 h2
  have hx6r : (1130600225082313351/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (454031849502614663/12800000000000000) := imul_nn (1130600225082313351/32000000000000000) (454031849502614663/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (4105517/1048576) (4252371/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (4081/1024) (73427/1048576) (by norm_num) hx6
  have hc6r : (-7169783569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-610710187/1000000000) := cos_encl2 _ (4081/1024) (isub (-7169783569/10000000000) (-610710187/1000000000) (imul_py (-3323295357/5000000000) (-265211789/400000000) pt84.1 hd6.1 (by norm_num)) (imul_nx (-104638571/2000000000) (104638571/2000000000) pt84.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7936898321/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-349385949/500000000) := sin_encl2 _ (4081/1024) (iadd (-7936898321/10000000000) (-349385949/500000000) (imul_py (-3735733927/5000000000) (-7453149447/10000000000) pt84.2 hd6.1 (by norm_num)) (imul_nx (-465430467/10000000000) (465430467/10000000000) pt84.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-7169783569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-610710187/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7936898321/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-349385949/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-2927052847/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-996461291/5000000000) := imul_px (-2927052847/10000000000) (-996461291/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-810056559/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1140146607/5000000000) := imul_px (-810056559/2500000000) (-1140146607/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (998763207/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8210550153/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (32005721/40000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (6014168087/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp31 rp32 h1 h2
  have hx7r : (1227869304053313149/32000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (616367039713552617/16000000000000000) := imul_nn (1227869304053313149/32000000000000000) (616367039713552617/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (704433/1048576) (864335/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (383/512) (79951/1048576) (by norm_num) hx7
  have hc7r : (3395120251/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7848827931/10000000000) := cos_encl2 _ (383/512) (isub (3395120251/5000000000) (7848827931/10000000000) (imul_nn (7308880451/10000000000) (3665093991/5000000000) pt85.1 hd7.1 (by norm_num)) (imul_px (-518639949/10000000000) (518639949/10000000000) pt85.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (6223404961/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (920123779/1250000000) := sin_encl2 _ (383/512) (iadd (6223404961/10000000000) (920123779/1250000000) (imul_nn (6782311383/10000000000) (680208381/1000000000) pt85.2 hd7.1 (by norm_num)) (imul_px (-279453211/5000000000) (279453211/5000000000) pt85.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3395120251/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (7848827931/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (6223404961/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (920123779/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (2012327451/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1483289617/5000000000) := imul_nn (2012327451/10000000000) (1483289617/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (922171213/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1391096923/5000000000) := imul_nn (922171213/5000000000) (1391096923/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (6007380279/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11177129387/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2461443169/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (740526501/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp34 rp35 h1 h2
  have hx8r : (1312127612799386531/32000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2634652433309481109/64000000000000000) := imul_nn (1312127612799386531/32000000000000000) (2634652433309481109/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (3465409/1048576) (3636031/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6935/2048) (85311/1048576) (by norm_num) hx8
  have hc8r : (-1979861283/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1894616979/2000000000) := cos_encl2 _ (6935/2048) (isub (-1979861283/2000000000) (-1894616979/2000000000) (imul_py (-2425562779/2500000000) (-4835070097/5000000000) pt86.1 hd8.1 (by norm_num)) (imul_nx (-197055299/10000000000) (197055299/10000000000) pt86.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3211413971/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1624668723/10000000000) := sin_encl2 _ (6935/2048) (iadd (-3211413971/10000000000) (-1624668723/10000000000) (imul_py (-2422049399/10000000000) (-482806659/2000000000) pt86.2 hd8.1 (by norm_num)) (imul_nx (-197341143/2500000000) (197341143/2500000000) pt86.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1979861283/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1894616979/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3211413971/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1624668723/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3499934763/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2582616419/10000000000) := imul_px (-3499934763/10000000000) (-2582616419/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-567703379/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-221464083/5000000000) := imul_px (-567703379/5000000000) (-221464083/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (626861379/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1074314121/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4355182959/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7183800927/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp37 rp38 h1 h2
  have hx9r : (346612177074641051/8000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2783883539486119637/64000000000000000) := imul_nn (346612177074641051/8000000000000000) (2783883539486119637/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 6 (5900763/1048576) (6081061/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11701/2048) (90149/1048576) (by norm_num) hx9
  have hc9r : (990642511/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8883850887/10000000000) := cos_encl2 _ (11701/2048) (isub (990642511/1250000000) (8883850887/10000000000) (imul_nn (4194468329/5000000000) (8420054317/10000000000) pt87.1 hd9.1 (by norm_num)) (imul_nx (-46379657/1000000000) (46379657/1000000000) pt87.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3059293001/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4650858003/10000000000) := sin_encl2 _ (11701/2048) (iadd (-3059293001/5000000000) (-4650858003/10000000000) (imul_py (-2697345237/5000000000) (-5374753531/10000000000) pt87.2 hd9.1 (by norm_num)) (imul_px (-90486941/1250000000) (90486941/1250000000) pt87.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (990642511/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (8883850887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3059293001/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4650858003/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (7840887/39062500) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1480642521/5000000000) := imul_nn (7840887/39062500) (1480642521/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-50988241/250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1177962033/10000000000) := imul_px (-50988241/250000000) (-1177962033/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1128678147/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1155579801/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3335418139/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (13189639821/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp89 rp90 h1 h2
  have hx10r : (145293119367865241/3200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1458687656412293223/32000000000000000) := imul_nn (145293119367865241/3200000000000000) (1458687656412293223/32000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (745399/524288) (839753/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (387/256) (47177/524288) (by norm_num) hx10
  have hc10r : (-310218217/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (59547689/400000000) := cos_encl2 _ (387/256) (isub (-310218217/10000000000) (59547689/400000000) (imul_nn (58804183/1000000000) (295216089/5000000000) pt88.1 hd10.1 (by norm_num)) (imul_px (-898260047/10000000000) (898260047/10000000000) pt88.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4944505681/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5017841563/5000000000) := sin_encl2 _ (387/256) (iadd (4944505681/5000000000) (5017841563/5000000000) (imul_nn (9942140213/10000000000) (399302171/400000000) pt88.2 hd10.1 (by norm_num)) (imul_px (-53128851/10000000000) (53128851/10000000000) pt88.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-310218217/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (59547689/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4944505681/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5017841563/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-4904983/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (117691509/2500000000) := imul_px (-4904983/500000000) (117691509/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (2345052449/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (317356313/1000000000) := imul_nn (2345052449/10000000000) (317356313/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (69009577/156250000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6013282023/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (9015888727/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16363202951/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-6013282023/10000000000) (-207028731/1250000000) hM hS10 (by norm_num)
  have e2 := imul_nn (35556411167/2000000000) (323940283421/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (-4904983/50000000) (117691509/250000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (42696944303/2500000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (326991713933/10000000000) := iadd (42696944303/2500000000) (326991713933/10000000000) (iadd (42942193453/2500000000) (322284053573/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (43545043087/5000000000) (238088385099/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-2045400369/2500000000) (-52827473/156250000) hM hI10 (by norm_num)
  have f3 := icmul (2345052449/1000000000) (317356313/100000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (29367706573/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (44563892417/2000000000) := isub (29367706573/5000000000) (44563892417/2000000000) (isub (45235522223/5000000000) (9850799463/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-117691509/5000000000) (4904983/1000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (23120751489/5000000000) (6282663259/1000000000) hT hi10 (by norm_num)
  have hY := iadd (1150152999/250000000) (3143784121/500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1942066707/10000000000) (9319696369/10000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-317356313/2000000000) (-219848667/2500000000) hM hi10 (by norm_num)
  have hYI := isub (-1062672039/10000000000) (5453238967/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-3922287597657/10000000000) (-398353/1024) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1267/256) hT h2s (by norm_num)
  have g1 := imul_nx (-184647978441/10000000000) (4809688497/1250000000) hw hr10 (by norm_num)
  have g2 := imul_nn (0) (3926664537/2500000000) hwi hi10 (by norm_num)
  have hZ := iadd (-184647978441/10000000000) (13546041531/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-485516677/10000000000) (2329924093/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-1244762730519/10000000000) (-182452866839/2000000000) hw hi10 (by norm_num)
  have hZI := isub (455889408759/5000000000) (311773163653/2500000000) g3 g4 (by norm_num)
  have hPR2 : (4306600089/312500000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (304440188671/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (60880330991/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (116871618447/5000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4306600089/312500000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (60880330991/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (1/2) (5/8) (1267/64) (331589/1048576) (4306600089/312500000) (60880330991/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

end RB2_GX_c1
end EM

#print axioms EM.RB2_GX_c1.tile0
#print axioms EM.RB2_GX_c1.tile1
#print axioms EM.RB2_GX_c1.tile2
#print axioms EM.RB2_GX_c1.tile3
#print axioms EM.RB2_GX_c1.tile4
#print axioms EM.RB2_GX_c1.tile5
#print axioms EM.RB2_GX_c1.tile6
#print axioms EM.RB2_GX_c1.tile7
