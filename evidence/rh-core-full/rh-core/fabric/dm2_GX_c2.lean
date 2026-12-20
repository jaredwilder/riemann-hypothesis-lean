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
namespace RB2_GX_c2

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

theorem pt0 : ((473129569/1250000000) ≤ Real.cos (1211/1024) ∧ Real.cos (1211/1024) ≤ (3785036553/10000000000)) ∧ ((9255997963/10000000000) ≤ Real.sin (1211/1024) ∧ Real.sin (1211/1024) ≤ (2313999491/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 5 8 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 4 8 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-9802232523/10000000000) ≤ Real.cos (3013/1024) ∧ Real.cos (3013/1024) ≤ (-4901116261/5000000000)) ∧ ((395789721/2000000000) ≤ Real.sin (3013/1024) ∧ Real.sin (3013/1024) ≤ (989474303/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 5 8 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 4 8 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-7138120127/10000000000) ≤ Real.cos (4845/2048) ∧ Real.cos (4845/2048) ≤ (-3569060063/5000000000)) ∧ ((1750843387/2500000000) ≤ Real.sin (4845/2048) ∧ Real.sin (4845/2048) ≤ (7003373549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 5 8 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 4 8 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((8733350197/10000000000) ≤ Real.cos (521/1024) ∧ Real.cos (521/1024) ≤ (4366675099/5000000000)) ∧ ((4871200501/10000000000) ≤ Real.sin (521/1024) ∧ Real.sin (521/1024) ≤ (2435600251/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 5 8 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 4 8 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2768915099/5000000000) ≤ Real.cos (8449/2048) ∧ Real.cos (8449/2048) ≤ (-5537830197/10000000000)) ∧ ((-8326610157/10000000000) ≤ Real.sin (8449/2048) ∧ Real.sin (8449/2048) ≤ (-2081652539/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 5 8 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 4 8 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((310843231/500000000) ≤ Real.cos (1843/2048) ∧ Real.cos (1843/2048) ≤ (6216864621/10000000000)) ∧ ((7832662017/10000000000) ≤ Real.sin (1843/2048) ∧ Real.sin (1843/2048) ≤ (3916331009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 5 8 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 4 8 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-918412569/1000000000) ≤ Real.cos (7267/2048) ∧ Real.cos (7267/2048) ≤ (-9184125689/10000000000)) ∧ ((-3956240049/10000000000) ≤ Real.sin (7267/2048) ∧ Real.sin (7267/2048) ≤ (-247265003/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 5 8 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 4 8 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((9216752483/10000000000) ≤ Real.cos (3013/512) ∧ Real.cos (3013/512) ≤ (2304188121/2500000000)) ∧ ((-969905719/2500000000) ≤ Real.sin (3013/512) ∧ Real.sin (3013/512) ≤ (-31036983/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 5 8 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 4 8 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-1203177221/10000000000) ≤ Real.cos (433/256) ∧ Real.cos (433/256) ≤ (-60158861/500000000)) ∧ ((9927354359/10000000000) ≤ Real.sin (433/256) ∧ Real.sin (433/256) ≤ (248183859/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 5 8 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 4 8 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-9045647607/10000000000) ≤ Real.cos (917/256) ∧ Real.cos (917/256) ≤ (-4522823803/5000000000)) ∧ ((-85267249/200000000) ≤ Real.sin (917/256) ∧ Real.sin (917/256) ≤ (-4263362449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 5 8 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 4 8 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((806443201/2000000000) ≤ Real.cos (2367/2048) ∧ Real.cos (2367/2048) ≤ (2016108003/5000000000)) ∧ ((9151023663/10000000000) ≤ Real.sin (2367/2048) ∧ Real.sin (2367/2048) ≤ (571938979/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 6 8 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 5 8 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4854089067/5000000000) ≤ Real.cos (2969/1024) ∧ Real.cos (2969/1024) ≤ (-9708178133/10000000000)) ∧ ((2398182089/10000000000) ≤ Real.sin (2969/1024) ∧ Real.sin (2969/1024) ≤ (239818209/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 6 8 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 5 8 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-3374123409/5000000000) ≤ Real.cos (2367/1024) ∧ Real.cos (2367/1024) ≤ (-6748246817/10000000000)) ∧ ((461236301/625000000) ≤ Real.sin (2367/1024) ∧ Real.sin (2367/1024) ≤ (7379780817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 6 8 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 5 8 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4511328367/5000000000) ≤ Real.cos (913/2048) ∧ Real.cos (913/2048) ≤ (1804531347/2000000000)) ∧ ((4311805359/10000000000) ≤ Real.sin (913/2048) ∧ Real.sin (913/2048) ≤ (53897567/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 6 8 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 5 8 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-610912923/1000000000) ≤ Real.cos (8305/2048) ∧ Real.cos (8305/2048) ≤ (-6109129229/10000000000)) ∧ ((-7916977963/10000000000) ≤ Real.sin (8305/2048) ∧ Real.sin (8305/2048) ≤ (-3958488981/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 6 8 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 5 8 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((6794889499/10000000000) ≤ Real.cos (1687/2048) ∧ Real.cos (1687/2048) ≤ (13589779/20000000)) ∧ ((1834214353/2500000000) ≤ Real.sin (1687/2048) ∧ Real.sin (1687/2048) ≤ (7336857413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 6 8 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 5 8 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9474293771/10000000000) ≤ Real.cos (7101/2048) ∧ Real.cos (7101/2048) ≤ (-947429377/1000000000)) ∧ ((-3199649599/10000000000) ≤ Real.sin (7101/2048) ∧ Real.sin (7101/2048) ≤ (-1599824799/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 6 8 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 5 8 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((8849744533/10000000000) ≤ Real.cos (2969/512) ∧ Real.cos (2969/512) ≤ (4424872267/5000000000)) ∧ ((-582049473/1250000000) ≤ Real.sin (2969/512) ∧ Real.sin (2969/512) ≤ (-4656395783/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 6 8 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 5 8 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((2499282333/5000000000) ≤ Real.cos (2145/2048) ∧ Real.cos (2145/2048) ≤ (4998564667/10000000000)) ∧ ((8661082569/10000000000) ≤ Real.sin (2145/2048) ∧ Real.sin (2145/2048) ≤ (866108257/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1144617289/1250000000) ≤ Real.cos (5587/2048) ∧ Real.cos (5587/2048) ≤ (-9156938311/10000000000)) ∧ ((160750643/400000000) ≤ Real.sin (5587/2048) ∧ Real.sin (5587/2048) ≤ (1004691519/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 4 4 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 3 4 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-1000574051/2000000000) ≤ Real.cos (2145/1024) ∧ Real.cos (2145/1024) ≤ (-2501435127/5000000000)) ∧ ((8658596261/10000000000) ≤ Real.sin (2145/1024) ∧ Real.sin (2145/1024) ≤ (4329298131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 4 4 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 3 4 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((9811761263/10000000000) ≤ Real.cos (199/1024) ∧ Real.cos (199/1024) ≤ (613235079/625000000)) ∧ ((1931150153/10000000000) ≤ Real.sin (199/1024) ∧ Real.sin (199/1024) ≤ (965575077/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 4 4 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 3 4 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-8057841311/10000000000) ≤ Real.cos (1933/512) ∧ Real.cos (1933/512) ≤ (-805784131/1000000000)) ∧ ((-5922093669/10000000000) ≤ Real.sin (1933/512) ∧ Real.sin (1933/512) ≤ (-1480523417/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 4 4 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 3 4 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((2169523687/2500000000) ≤ Real.cos (1065/2048) ∧ Real.cos (1065/2048) ≤ (8678094749/10000000000)) ∧ ((4968970873/10000000000) ≤ Real.sin (1065/2048) ∧ Real.sin (1065/2048) ≤ (2484485437/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 7 (by norm_num) (1) 4 4 (2396743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 3 4 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 8 (by norm_num) (1) 4 4 (1048575/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 3 4 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((1639028127/5000000000) ≤ Real.cos (2533/2048) ∧ Real.cos (2533/2048) ≤ (655611251/2000000000)) ∧ ((590465743/625000000) ≤ Real.sin (2533/2048) ∧ Real.sin (2533/2048) ≤ (9447451889/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-9935915449/10000000000) ≤ Real.cos (3101/1024) ∧ Real.cos (3101/1024) ≤ (-1241989431/1250000000)) ∧ ((565151353/5000000000) ≤ Real.sin (3101/1024) ∧ Real.sin (3101/1024) ≤ (1130302707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-7853892847/10000000000) ≤ Real.cos (5067/2048) ∧ Real.cos (5067/2048) ≤ (-3926946423/5000000000)) ∧ ((6190021579/10000000000) ≤ Real.sin (5067/2048) ∧ Real.sin (5067/2048) ≤ (309501079/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((8052107003/10000000000) ≤ Real.cos (325/512) ∧ Real.cos (325/512) ≤ (2013026751/2500000000)) ∧ ((5929888093/10000000000) ≤ Real.sin (325/512) ∧ Real.sin (325/512) ≤ (2964944047/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-2162448511/5000000000) ≤ Real.cos (8735/2048) ∧ Real.cos (8735/2048) ≤ (-4324897021/10000000000)) ∧ ((-2254097183/2500000000) ≤ Real.sin (8735/2048) ∧ Real.sin (8735/2048) ≤ (-9016388731/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((39683641/80000000) ≤ Real.cos (1077/1024) ∧ Real.cos (1077/1024) ≤ (2480227563/5000000000)) ∧ ((271342663/312500000) ≤ Real.sin (1077/1024) ∧ Real.sin (1077/1024) ≤ (8682965217/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-2105635841/2500000000) ≤ Real.cos (475/128) ∧ Real.cos (475/128) ≤ (-8422543363/10000000000)) ∧ ((-2695401793/5000000000) ≤ Real.sin (475/128) ∧ Real.sin (475/128) ≤ (-1078160717/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((4872241579/5000000000) ≤ Real.cos (3101/512) ∧ Real.cos (3101/512) ≤ (9744483159/10000000000)) ∧ ((-89844737/400000000) ≤ Real.sin (3101/512) ∧ Real.sin (3101/512) ≤ (-280764803/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-740676819/2500000000) ≤ Real.cos (3833/2048) ∧ Real.cos (3833/2048) ≤ (-118508291/400000000)) ∧ ((9551040027/10000000000) ≤ Real.sin (3833/2048) ∧ Real.sin (3833/2048) ≤ (2387760007/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-4046201279/5000000000) ≤ Real.cos (965/256) ∧ Real.cos (965/256) ≤ (-8092402557/10000000000)) ∧ ((-2937389183/5000000000) ≤ Real.sin (965/256) ∧ Real.sin (965/256) ≤ (-1174955673/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((7103901711/10000000000) ≤ Real.cos (11269/2048) ∧ Real.cos (11269/2048) ≤ (443993857/625000000)) ∧ ((-7038080739/10000000000) ≤ Real.sin (11269/2048) ∧ Real.sin (11269/2048) ≤ (-3519040369/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 5 8 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 4 8 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((3436654919/5000000000) ≤ Real.cos (1665/2048) ∧ Real.cos (1665/2048) ≤ (6873309839/10000000000)) ∧ ((3631721763/5000000000) ≤ Real.sin (1665/2048) ∧ Real.sin (1665/2048) ≤ (7263443527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 5 8 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 4 8 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-6580801807/10000000000) ≤ Real.cos (293/128) ∧ Real.cos (293/128) ≤ (-3290400903/5000000000)) ∧ ((7529478573/10000000000) ≤ Real.sin (293/128) ∧ Real.sin (293/128) ≤ (3764739287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 5 8 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 4 8 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-8673193757/10000000000) ≤ Real.cos (7501/2048) ∧ Real.cos (7501/2048) ≤ (-2168298439/2500000000)) ∧ ((-2488760237/5000000000) ≤ Real.sin (7501/2048) ∧ Real.sin (7501/2048) ≤ (-4977520473/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 15 (by norm_num) (5/8) 5 8 (3087895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 4 8 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((292090821/1250000000) ≤ Real.cos (5067/1024) ∧ Real.cos (5067/1024) ≤ (2336726569/10000000000)) ∧ ((-9723153241/10000000000) ≤ Real.sin (5067/1024) ∧ Real.sin (5067/1024) ≤ (-243078831/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 16 (by norm_num) (5/8) 5 8 (1482909/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 4 8 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((2761448841/10000000000) ≤ Real.cos (661/512) ∧ Real.cos (661/512) ≤ (1380724421/5000000000)) ∧ ((4805580097/5000000000) ≤ Real.sin (661/512) ∧ Real.sin (661/512) ≤ (1922232039/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 9 16 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 8 16 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-1999252853/2000000000) ≤ Real.cos (3189/1024) ∧ Real.cos (3189/1024) ≤ (-1249533033/1250000000)) ∧ ((273314371/10000000000) ≤ Real.sin (3189/1024) ∧ Real.sin (3189/1024) ≤ (68328593/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 9 16 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 8 16 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-8477470917/10000000000) ≤ Real.cos (5289/2048) ∧ Real.cos (5289/2048) ≤ (-2119367729/2500000000)) ∧ ((132600167/250000000) ≤ Real.sin (5289/2048) ∧ Real.sin (5289/2048) ≤ (5304006681/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 9 16 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 8 16 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((7246610659/10000000000) ≤ Real.cos (1557/2048) ∧ Real.cos (1557/2048) ≤ (362330533/500000000)) ∧ ((861381829/1250000000) ≤ Real.sin (1557/2048) ∧ Real.sin (1557/2048) ≤ (6891054633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 9 16 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 8 16 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-3023104059/10000000000) ≤ Real.cos (4511/1024) ∧ Real.cos (4511/1024) ≤ (-1511552029/5000000000)) ∧ ((-1906419071/2000000000) ≤ Real.sin (4511/1024) ∧ Real.sin (4511/1024) ≤ (-4766047677/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 9 16 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 8 16 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((1792659503/5000000000) ≤ Real.cos (1233/1024) ∧ Real.cos (1233/1024) ≤ (3585319007/10000000000)) ∧ ((37340699/40000000) ≤ Real.sin (1233/1024) ∧ Real.sin (1233/1024) ≤ (9335174751/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 9 16 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 8 16 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-7438776013/10000000000) ≤ Real.cos (7933/2048) ∧ Real.cos (7933/2048) ≤ (-1859694003/2500000000)) ∧ ((-835394849/1250000000) ≤ Real.sin (7933/2048) ∧ Real.sin (7933/2048) ≤ (-6683158791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 9 16 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 8 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((9984791851/10000000000) ≤ Real.cos (12755/2048) ∧ Real.cos (12755/2048) ≤ (2496197963/2500000000)) ∧ ((-55129999/1000000000) ≤ Real.sin (12755/2048) ∧ Real.sin (12755/2048) ≤ (-551299989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 9 16 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 8 16 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-2310994269/5000000000) ≤ Real.cos (4201/2048) ∧ Real.cos (4201/2048) ≤ (-4621988537/10000000000)) ∧ ((354710523/400000000) ≤ Real.sin (4201/2048) ∧ Real.sin (4201/2048) ≤ (2216940769/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 9 16 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 8 16 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 10 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 9 16 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 10 16 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 9 16 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1267/64) ≤ t) (h4 : t ≤ (159/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1267/64) ≤ t ∧ t ≤ (159/8) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (439108738884135369/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (55105200854586303/4000000000000000) := imul_nn (439108738884135369/32000000000000000) (55105200854586303/4000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (605711/524288) (634353/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1211/1024) (14321/524288) (by norm_num) hx2
  have hc2r : (3530795633/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (504733179/1250000000) := cos_encl2 _ (1211/1024) (isub (3530795633/10000000000) (504733179/1250000000) (imul_nn (59119133/156250000) (3785036553/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-252828879/10000000000) (252828879/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9149156131/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9359386767/10000000000) := sin_encl2 _ (1211/1024) (iadd (9149156131/10000000000) (9359386767/10000000000) (imul_nn (4626272467/5000000000) (2313999491/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-103388803/10000000000) (103388803/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (3530795633/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (504733179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9149156131/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9359386767/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (2289437157/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1427601351/5000000000) := imul_nn (2289437157/10000000000) (1427601351/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (5932492329/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1654521853/2500000000) := imul_nn (5932492329/10000000000) (1654521853/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (12289437157/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6427601351/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5932492329/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1654521853/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (695970884870657263/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (174679353898370841/8000000000000000) := imul_nn (695970884870657263/32000000000000000) (174679353898370841/8000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3040239/1048576) (3130385/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (3013/1024) (45073/1048576) (by norm_num) hx3
  have hc3r : (-1977459511/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9708111663/10000000000) := cos_encl2 _ (3013/1024) (isub (-1977459511/2000000000) (-9708111663/10000000000) (imul_py (-9802232523/10000000000) (-1958635339/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-10633129/1250000000) (10633129/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (388942937/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (600074301/2500000000) := sin_encl2 _ (3013/1024) (iadd (388942937/2500000000) (600074301/2500000000) (imul_nn (988560173/5000000000) (989474303/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-210674299/5000000000) (210674299/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1977459511/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9708111663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (388942937/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (600074301/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5708435571/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-122144477/250000000) := imul_px (-5708435571/10000000000) (-122144477/250000000) hp3 hc3 (by norm_num)
  have hi3 : (782969677/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (692906321/5000000000) := imul_nn (782969677/10000000000) (692906321/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (3290500793/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3984711811/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3357731003/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4001950027/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (878217477768859893/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (11021040170910201/400000000000000) := imul_nn (878217477768859893/32000000000000000) (11021040170910201/400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1211919/524288) (1268721/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (4845/2048) (28401/524288) (by norm_num) hx4
  have hc4r : (-3758748567/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6748269873/10000000000) := cos_encl2 _ (4845/2048) (isub (-3758748567/5000000000) (-6748269873/10000000000) (imul_py (-7138120127/10000000000) (-44547793/62500000) pt6.1 hd4.1 (by norm_num)) (imul_px (-379377007/10000000000) (379377007/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1321284339/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (369502493/500000000) := sin_encl2 _ (4845/2048) (iadd (1321284339/2000000000) (369502493/500000000) (imul_nn (3496549003/5000000000) (7003373549/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-386676311/10000000000) (386676311/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-3758748567/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6748269873/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1321284339/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (369502493/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-469843683/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-177331063/625000000) := imul_px (-469843683/1250000000) (-177331063/625000000) hp4 hc4 (by norm_num)
  have hi4 : (21700447/78125000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3695025811/10000000000) := imul_nn (21700447/78125000) (3695025811/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1411126061/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2566063307/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (4746559611/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2339785173/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (2039157835052822589/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (25590062807716341/800000000000000) := imul_nn (2039157835052822589/64000000000000000) (25590062807716341/800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (467571/1048576) (599437/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (521/1024) (65933/1048576) (by norm_num) hx5
  have hc5r : (8409791277/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9039644509/10000000000) := cos_encl2 _ (521/1024) (isub (8409791277/10000000000) (9039644509/10000000000) (imul_nn (2179021397/2500000000) (4366675099/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-306294311/10000000000) (306294311/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (431242991/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1355085353/2500000000) := sin_encl2 _ (521/1024) (iadd (431242991/1000000000) (1355085353/2500000000) (imul_nn (243078541/500000000) (2435600251/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-54914091/1000000000) (54914091/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (8409791277/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (9039644509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (431242991/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1355085353/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (768898139/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (4042653491/10000000000) := imul_nn (768898139/2500000000) (4042653491/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1577123247/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (151503207/625000000) := imul_nn (1577123247/10000000000) (151503207/625000000) hp5 hs5 (by norm_num)
  have hS5 : (2948922339/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1834956021/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (11070242469/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (14122977177/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (2270159247510762307/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (56977951121480451/1600000000000000) := imul_nn (2270159247510762307/64000000000000000) (56977951121480451/1600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (2126149/524288) (2199739/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (8449/2048) (36795/524288) (by norm_num) hx6
  have hc6r : (-1224439827/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2469911681/5000000000) := cos_encl2 _ (8449/2048) (isub (-1224439827/2000000000) (-2469911681/5000000000) (imul_py (-2768915099/5000000000) (-5524192299/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-584368937/10000000000) (584368937/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4357630013/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-197936363/250000000) := sin_encl2 _ (8449/2048) (iadd (-4357630013/5000000000) (-197936363/250000000) (imul_py (-8326610157/10000000000) (-8306104389/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-388649869/10000000000) (388649869/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1224439827/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2469911681/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4357630013/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-197936363/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-312422269/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-161200611/1000000000) := imul_px (-312422269/1250000000) (-161200611/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-142319647/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2583692599/10000000000) := imul_px (-142319647/400000000) (-2583692599/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1699233263/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1512554799/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3756125647/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5769642289/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (2465468158851898193/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (77349928424984109/2000000000000000) := imul_nn (2465468158851898193/64000000000000000) (77349928424984109/2000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (431921/524288) (511695/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1843/2048) (39887/524288) (by norm_num) hx7
  have hc7r : (1120595347/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1703190283/2500000000) := cos_encl2 _ (1843/2048) (isub (1120595347/2000000000) (1703190283/2500000000) (imul_nn (3099436623/5000000000) (6216864621/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-595896511/10000000000) (595896511/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (7337025379/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (332225249/400000000) := sin_encl2 _ (1843/2048) (iadd (7337025379/10000000000) (332225249/400000000) (imul_nn (3904997293/5000000000) (3916331009/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-472969207/10000000000) (472969207/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1120595347/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1703190283/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (7337025379/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (332225249/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (103779681/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (643745661/2500000000) := imul_nn (103779681/625000000) (643745661/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (434874069/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (784808679/2500000000) := imul_nn (434874069/2000000000) (784808679/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2529470711/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10137756639/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (9686621639/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (7339259647/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (2634652433307167567/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (330631205127235593/8000000000000000) := imul_nn (2634652433307167567/64000000000000000) (330631205127235593/8000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (1817645/524288) (1903059/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7267/2048) (42707/524288) (by norm_num) hx8
  have hc8r : (-4753194841/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8831392141/10000000000) := cos_encl2 _ (7267/2048) (isub (-4753194841/5000000000) (-8831392141/10000000000) (imul_py (-918412569/1000000000) (-9153656133/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-40282999/1250000000) (40282999/1250000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1176088161/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3195002101/10000000000) := sin_encl2 _ (7267/2048) (iadd (-1176088161/2500000000) (-3195002101/10000000000) (imul_py (-3956240049/10000000000) (-492889337/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-149622519/2000000000) (149622519/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4753194841/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8831392141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1176088161/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3195002101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-52515901/156250000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-601918451/2500000000) := imul_px (-52515901/156250000) (-601918451/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1663240501/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-871043063/10000000000) := imul_px (-1663240501/10000000000) (-871043063/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (848961879/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1546016567/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4011690569/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13807476231/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (695970884870951207/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (349358707796600649/8000000000000000) := imul_nn (695970884870951207/16000000000000000) (349358707796600649/8000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 6 (6080479/1048576) (6260769/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (3013/512) (90145/1048576) (by norm_num) hx9
  have hc9r : (4424583167/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1193784959/1250000000) := cos_encl2 _ (3013/512) (isub (4424583167/5000000000) (1193784959/1250000000) (imul_nn (4591346761/5000000000) (2304188121/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-83381797/2500000000) (83381797/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2335988803/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61458633/200000000) := sin_encl2 _ (3013/512) (iadd (-2335988803/5000000000) (-61458633/200000000) (imul_py (-969905719/2500000000) (-193264319/500000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-79235473/1000000000) (79235473/1000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4424583167/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1193784959/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2335988803/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-61458633/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2241302993/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (795857019/2500000000) := imul_nn (2241302993/10000000000) (795857019/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-389331653/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-194576829/2500000000) := imul_px (-389331653/2500000000) (-194576829/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (3939226751/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (10913510911/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3233027263/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2605833783/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (291737531282227037/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (183055514893097571/4000000000000000) := imul_nn (291737531282227037/6400000000000000) (183055514893097571/4000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (839501/524288) (934067/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (433/256) (47283/524288) (by norm_num) hx10
  have hc10r : (-524619329/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60596837/2000000000) := cos_encl2 _ (433/256) (isub (-524619329/2500000000) (-60596837/2000000000) (imul_py (-1203177221/10000000000) (-29957107/250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-179060019/2000000000) (179060019/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2444618557/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10035863097/10000000000) := sin_encl2 _ (433/256) (iadd (2444618557/2500000000) (10035863097/10000000000) (imul_nn (1977396593/2000000000) (248183859/250000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-108508737/10000000000) (108508737/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-524619329/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-60596837/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2444618557/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (10035863097/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-331798551/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-3592441/500000000) := imul_px (-331798551/5000000000) (-3592441/500000000) hp10 hc10 (by norm_num)
  have hi10 : (2318839983/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1586810021/5000000000) := imul_nn (2318839983/10000000000) (1586810021/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (3275629649/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (10841662091/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (8784894509/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16202788957/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (1519066655317174439/32000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (381265348375082817/8000000000000000) := imul_nn (1519066655317174439/32000000000000000) (381265348375082817/8000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (3657623/1048576) (3854441/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (917/256) (98409/1048576) (by norm_num) hx11
  have hc11r : (-590360297/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2151423529/2500000000) := cos_encl2 _ (917/256) (isub (-590360297/625000000) (-2151423529/2500000000) (imul_py (-9045647607/10000000000) (-9005811261/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_nx (-80023429/2000000000) (80023429/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-5112297707/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3395651667/10000000000) := sin_encl2 _ (917/256) (iadd (-5112297707/10000000000) (-3395651667/10000000000) (imul_py (-85267249/200000000) (-1061146731/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-848935257/10000000000) (848935257/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-590360297/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2151423529/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-5112297707/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3395651667/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-2848006383/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1922716187/10000000000) := imul_px (-2848006383/10000000000) (-1922716187/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-1541416379/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-6069353/80000000) := imul_px (-1541416379/10000000000) (-6069353/80000000) hp11 hs11 (by norm_num)
  have hS11 : (213811633/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (557434119/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (724347813/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1930514979/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-557434119/1250000000) (-40089681/2500000000) hM hS11 (by norm_num)
  have e2 := imul_nn (2240597361/156250000) (306951881661/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-31328070213/10000000000) (-21149878057/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (107610687939/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (3570520561/125000000) := iadd (107610687939/10000000000) (3570520561/125000000) (iadd (17367344769/1250000000) (306791522937/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1058200543/1250000000) (88632024921/5000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-1930514979/2500000000) (-1358152149/5000000000) hM hI11 (by norm_num)
  have f3 := icmul (-16955580169/10000000000) (-66762883/80000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (19527269017/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (201941689927/10000000000) := isub (19527269017/10000000000) (201941689927/10000000000) (isub (5590954321/5000000000) (92493054879/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (72101857/1000000000) (178000399/1250000000) hM hr11 (by norm_num)
  have u2 := imul_px (-30635650533/10000000000) (-15019277833/10000000000) hT hi11 (by norm_num)
  have hY := iadd (-29914631963/10000000000) (-13595274641/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-56604126863/10000000000) (-19031886007/5000000000) hT hr11 (by norm_num)
  have v2 := imul_nx (284500921/10000000000) (77070819/1000000000) hM hi11 (by norm_num)
  have hYI := isub (-57374835053/10000000000) (-7669654587/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-25301/64) (-490129699707/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (159/32) hT h2s (by norm_num)
  have g1 := imul_nx (188476061471/2500000000) (56294851169/500000000) hw hr11 (by norm_num)
  have g2 := imul_px (-3829456317/5000000000) (0) hwi hi11 (by norm_num)
  have hZ := iadd (2984981333/40000000) (56294851169/500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3537757929/2500000000) (0) hwi hr11 (by norm_num)
  have g4 := imul_nx (29747701633/1000000000) (121873049391/2000000000) hw hi11 (by norm_num)
  have hZI := isub (-623516278671/10000000000) (-29747701633/1000000000) g3 g4 (by norm_num)
  have hPR2 : (24012339799/2000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (309128483767/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (530903083/156250000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (114187746847/5000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (24012339799/2000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (530903083/156250000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (1/2) (5/8) (159/8) (5058523/16777216) (24012339799/2000000000) (530903083/156250000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (631/32) ≤ t) (h4 : t ≤ (159/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (631/32) ≤ t ∧ t ≤ (159/8) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2r : (218687935466368917/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (55105200854586303/4000000000000000) := imul_nn (218687935466368917/16000000000000000) (55105200854586303/4000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (577551/524288) (634353/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2367/2048) (28401/524288) (by norm_num) hx2
  have hc2r : (1765291653/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4527932527/10000000000) := cos_encl2 _ (2367/2048) (isub (1765291653/5000000000) (4527932527/10000000000) (imul_nn (4026299827/10000000000) (2016108003/5000000000) pt30.1 hd2.1 (by norm_num)) (imul_px (-495716521/10000000000) (495716521/10000000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1783833887/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9369451259/10000000000) := sin_encl2 _ (2367/2048) (iadd (1783833887/2000000000) (9369451259/10000000000) (imul_nn (913759703/1000000000) (571938979/625000000) pt30.2 hd2.1 (by norm_num)) (imul_px (-43685519/2000000000) (43685519/2000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (1765291653/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4527932527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1783833887/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9369451259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (419859381/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (91750051/312500000) := imul_nn (419859381/2000000000) (91750051/312500000) hp2 hc2 (by norm_num)
  have hi2 : (5303368643/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1215067761/2000000000) := imul_nn (5303368643/10000000000) (1215067761/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (2419859381/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (404250051/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5303368643/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1215067761/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp34 rp35 h1 h2
  have hx3r : (346612177074494659/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (174679353898370841/8000000000000000) := imul_nn (346612177074494659/16000000000000000) (174679353898370841/8000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2950127/1048576) (3130385/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2969/1024) (90129/1048576) (by norm_num) hx3
  have hc3r : (-2478577697/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9466183271/10000000000) := cos_encl2 _ (2969/1024) (isub (-2478577697/2500000000) (-9466183271/10000000000) (imul_py (-4854089067/5000000000) (-386892637/400000000) pt33.1 hd3.1 (by norm_num)) (imul_px (-103066327/5000000000) (103066327/5000000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1554869203/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1616318021/5000000000) := sin_encl2 _ (2969/1024) (iadd (1554869203/10000000000) (1616318021/5000000000) (imul_nn (477864631/2000000000) (239818209/1000000000) pt33.2 hd3.1 (by norm_num)) (imul_nx (-13038343/156250000) (13038343/156250000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2478577697/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9466183271/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1554869203/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1616318021/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1247388849/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4152731287/10000000000) := imul_px (-1247388849/2500000000) (-4152731287/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (341053717/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1626882287/10000000000) := imul_nn (341053717/5000000000) (1626882287/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (7109741509/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1756654069/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5985476077/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1925555273/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4r : (437375870933031249/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (11021040170910201/400000000000000) := imul_nn (437375870933031249/16000000000000000) (11021040170910201/400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (577551/262144) (634353/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (2367/1024) (28401/262144) (by norm_num) hx4
  have hc4r : (-3773890627/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-590910753/1000000000) := cos_encl2 _ (2367/1024) (isub (-3773890627/5000000000) (-590910753/1000000000) (imul_py (-3374123409/5000000000) (-3354320983/5000000000) pt36.1 hd4.1 (by norm_num)) (imul_px (-199883609/2500000000) (199883609/2500000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (264214251/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8110894091/10000000000) := sin_encl2 _ (2367/1024) (iadd (264214251/400000000) (8110894091/10000000000) (imul_nn (7336469549/10000000000) (7379780817/10000000000) pt36.2 hd4.1 (by norm_num)) (imul_nx (-365556637/5000000000) (365556637/5000000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-3773890627/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-590910753/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (264214251/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8110894091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-198340767/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1044592043/5000000000) := imul_px (-198340767/625000000) (-1044592043/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1167672541/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1705106071/5000000000) := imul_nn (1167672541/5000000000) (1705106071/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3936289237/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6694086259/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (8320821159/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5556216617/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5r : (1015555322745328377/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (25590062807716341/800000000000000) := imul_nn (1015555322745328377/32000000000000000) (25590062807716341/800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (83871/262144) (149857/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (913/2048) (32993/262144) (by norm_num) hx5
  have hc5r : (1681703871/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4782666629/5000000000) := cos_encl2 _ (913/2048) (isub (1681703871/2000000000) (4782666629/5000000000) (imul_nn (4475597939/5000000000) (1804531347/2000000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-542676523/10000000000) (542676523/10000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (3142078883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5447381661/10000000000) := sin_encl2 _ (913/2048) (iadd (3142078883/10000000000) (5447381661/10000000000) (imul_nn (267353449/625000000) (53897567/125000000) pt39.2 hd5.1 (by norm_num)) (imul_px (-1135576301/10000000000) (1135576301/10000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1681703871/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4782666629/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (3142078883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (5447381661/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (125736619/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (109318601/312500000) := imul_nn (125736619/500000000) (109318601/312500000) hp5 hc5 (by norm_num)
  have hi5 : (469850111/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (996097263/5000000000) := imul_nn (469850111/5000000000) (996097263/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (6451021617/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (10192281491/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9260521381/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (163807847/125000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp43 rp44 h1 h2
  have hx6r : (1130600225082313351/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (56977951121480451/1600000000000000) := imul_nn (1130600225082313351/32000000000000000) (56977951121480451/1600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (4105229/1048576) (4399091/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (8305/2048) (146931/1048576) (by norm_num) hx6
  have hc6r : (-902311299/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-154368507/312500000) := cos_encl2 _ (8305/2048) (isub (-902311299/1250000000) (-154368507/312500000) (imul_py (-610912923/1000000000) (-3024576693/5000000000) pt42.1 hd6.1 (by norm_num)) (imul_nx (-554680581/5000000000) (554680581/5000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8773015549/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-872902017/1250000000) := sin_encl2 _ (8305/2048) (iadd (-8773015549/10000000000) (-872902017/1250000000) (imul_py (-7916977963/10000000000) (-3919626861/5000000000) pt42.2 hd6.1 (by norm_num)) (imul_nx (-428018793/5000000000) (428018793/5000000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-902311299/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-154368507/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8773015549/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-872902017/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-23556027/100000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-644265659/5000000000) := imul_px (-23556027/100000000) (-644265659/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2862889329/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-455388217/2500000000) := imul_px (-2862889329/10000000000) (-455388217/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (4095418917/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8903750173/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1599408013/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2820768723/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7r : (1227869304053313149/32000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (77349928424984109/2000000000000000) := imul_nn (1227869304053313149/32000000000000000) (77349928424984109/2000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (22007/32768) (31977/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1687/2048) (4985/32768) (by norm_num) hx7
  have hc7r : (5600103429/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (158220931/200000000) := cos_encl2 _ (1687/2048) (isub (5600103429/10000000000) (158220931/200000000) (imul_nn (6716260479/10000000000) (13589779/20000000) pt45.1 hd7.1 (by norm_num)) (imul_px (-22323141/200000000) (22323141/200000000) pt45.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1554562363/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (523160301/625000000) := sin_encl2 _ (1687/2048) (iadd (1554562363/2500000000) (523160301/625000000) (imul_nn (1450391371/2000000000) (7336857413/10000000000) pt45.2 hd7.1 (by norm_num)) (imul_px (-1033707403/10000000000) (1033707403/10000000000) pt45.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (5600103429/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (158220931/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1554562363/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (523160301/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1301284457/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (36632613/156250000) := imul_nn (1301284457/10000000000) (36632613/156250000) hp7 hc7 (by norm_num)
  have hi7 : (144492177/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (620167073/2500000000) := imul_nn (144492177/1000000000) (620167073/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2698351687/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2249647481/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3921276911/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (860233949/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp49 rp50 h1 h2
  have hx8r : (1312127612799386531/32000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (330631205127235593/8000000000000000) := imul_nn (1312127612799386531/32000000000000000) (330631205127235593/8000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (1732653/524288) (1903059/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7101/2048) (85203/524288) (by norm_num) hx8
  have hc8r : (-9994274669/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-441460219/500000000) := cos_encl2 _ (7101/2048) (isub (-9994274669/10000000000) (-441460219/500000000) (imul_py (-9474293771/10000000000) (-4674592639/5000000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-259990449/5000000000) (259990449/5000000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-592416797/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-808856649/5000000000) := sin_encl2 _ (7101/2048) (iadd (-592416797/1250000000) (-808856649/5000000000) (imul_py (-3199649599/10000000000) (-126295923/400000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-1539684777/10000000000) (1539684777/10000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9994274669/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-441460219/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-592416797/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-808856649/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2724709677/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1856110421/10000000000) := imul_px (-2724709677/10000000000) (-1856110421/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1292070777/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-85020529/2500000000) := imul_px (-1292070777/10000000000) (-85020529/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (2671993697/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1174015873/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1310096609/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3355915267/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp52 rp53 h1 h2
  have hx9r : (346612177074641051/8000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (349358707796600649/8000000000000000) := imul_nn (346612177074641051/8000000000000000) (349358707796600649/8000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 6 (5900255/1048576) (6260769/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2969/512) (180257/1048576) (by norm_num) hx9
  have hc9r : (791851687/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4825104551/5000000000) := cos_encl2 _ (2969/512) (isub (791851687/1000000000) (4825104551/5000000000) (imul_nn (4359490719/5000000000) (4424872267/5000000000) pt51.1 hd9.1 (by norm_num)) (imul_nx (-100058071/1250000000) (100058071/1250000000) pt51.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6177724139/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-766566227/2500000000) := sin_encl2 _ (2969/512) (iadd (-6177724139/10000000000) (-766566227/2500000000) (imul_py (-582049473/1250000000) (-4587593263/10000000000) pt51.2 hd9.1 (by norm_num)) (imul_px (-304265671/2000000000) (304265671/2000000000) pt51.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (791851687/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4825104551/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6177724139/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-766566227/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (380979499/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (305524091/1250000000) := imul_nn (380979499/2500000000) (305524091/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-1564686139/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-295051229/5000000000) := imul_px (-1564686139/10000000000) (-295051229/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (4195911693/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (369884991/312500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2492898453/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1283355861/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-1109654973/2500000000) (-1048977923/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (4915684137/500000000) (127533488687/5000000000) hT hI9 (by norm_num)
  have e3 := icmul (3428815491/2500000000) (2749716819/1250000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (26897581203/2500000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (276015734003/10000000000) := iadd (26897581203/2500000000) (276015734003/10000000000) (iadd (1466797857/156250000) (254017999451/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1292783339/156250000) (58811713569/2500000000) hT hS9 (by norm_num)
  have f2 := imul_py (-4812584479/10000000000) (-623224613/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (-14082175251/10000000000) (-2655461061/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (22323876261/2500000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (127070807003/5000000000) := isub (22323876261/2500000000) (127070807003/5000000000) (isub (41992291461/5000000000) (48011887751/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-916572273/10000000000) (-380979499/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-31098137013/10000000000) (-11636082843/10000000000) hT hi9 (by norm_num)
  have hY := iadd (-16007354643/5000000000) (-6008531171/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (30049757983/10000000000) (48578330469/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (73762807/5000000000) (586757303/10000000000) hM hi9 (by norm_num)
  have hYI := isub (736575017/250000000) (9686160971/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-25299/64) (-398321/1024) hm hsq (by norm_num)
  have hwi := imul_nn (631/128) (159/16) hT h2s (by norm_num)
  have g1 := imul_py (-966181747277/10000000000) (-296390888713/5000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-15549068507/10000000000) (-290902071/1000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-122716351973/1250000000) (-74461349767/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1502487899/2000000000) (4857833047/2000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (229541212083/10000000000) (618515541103/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-76375387701/1250000000) (-200441452/9765625) g3 g4 (by norm_num)
  have hPR2 : (26127188959/2500000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (71626858277/2500000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5942266649/1000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (237509631751/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (26127188959/2500000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5942266649/1000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (5/8) (3/4) (159/8) (132791/524288) (26127188959/2500000000) (5942266649/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (313/16) ≤ t) (h4 : t ≤ (631/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (313/16) ≤ t ∧ t ≤ (631/32) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (108477533757485691/8000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (218687935466943127/16000000000000000) := imul_nn (108477533757485691/8000000000000000) (218687935466943127/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1041339/1048576) (1155141/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2145/2048) (56901/1048576) (by norm_num) hx2
  have hc2r : (565151401/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2734279253/5000000000) := cos_encl2 _ (2145/2048) (isub (565151401/1250000000) (2734279253/5000000000) (imul_nn (4991205047/10000000000) (4998564667/10000000000) pt54.1 hd2.1 (by norm_num)) (imul_px (-469993839/10000000000) (469993839/10000000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (8377083231/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4466164897/5000000000) := sin_encl2 _ (2145/2048) (iadd (8377083231/10000000000) (4466164897/5000000000) (imul_nn (1729666091/2000000000) (866108257/1000000000) pt54.2 hd2.1 (by norm_num)) (imul_px (-33905903/1250000000) (33905903/1250000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (565151401/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2734279253/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (8377083231/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4466164897/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (452121013/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3251625217/10000000000) := imul_nn (452121013/2000000000) (3251625217/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (523567577/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (10622393/20000000) := imul_nn (523567577/1250000000) (10622393/20000000) hp2 hs2 (by norm_num)
  have hS2 : (2452121013/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (13251625217/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (523567577/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (10622393/20000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp58 rp59 h1 h2
  have hx3r : (171932823176413357/8000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (693224354150138369/32000000000000000) := imul_nn (171932823176413357/8000000000000000) (693224354150138369/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (173149/65536) (184419/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5587/2048) (5635/65536) (by norm_num) hx3
  have hc3r : (-9502484987/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4388771223/5000000000) := cos_encl2 _ (5587/2048) (isub (-9502484987/10000000000) (-4388771223/5000000000) (imul_py (-1144617289/1250000000) (-9123089121/10000000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-13821867/400000000) (13821867/400000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3216566899/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2403054817/5000000000) := sin_encl2 _ (5587/2048) (iadd (3216566899/10000000000) (2403054817/5000000000) (imul_nn (4003910457/10000000000) (1004691519/2500000000) pt57.2 hd3.1 (by norm_num)) (imul_nx (-393671779/5000000000) (393671779/5000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9502484987/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4388771223/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3216566899/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2403054817/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4168659363/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2925846261/10000000000) := imul_px (-4168659363/10000000000) (-2925846261/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (536094259/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (210839943/1000000000) := imul_nn (536094259/5000000000) (210839943/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (4045972851/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2581444739/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2630364567/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (741959593/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (216955067515116927/8000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (43737587093360609/1600000000000000) := imul_nn (216955067515116927/8000000000000000) (43737587093360609/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1041339/524288) (1155141/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2145/1024) (56901/524288) (by norm_num) hx4
  have hc4r : (-2971294047/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-504211073/1250000000) := cos_encl2 _ (2145/1024) (isub (-2971294047/5000000000) (-504211073/1250000000) (imul_py (-1000574051/2000000000) (-4973406423/10000000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-939717839/10000000000) (939717839/10000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (8064640719/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4600778997/5000000000) := sin_encl2 _ (2145/1024) (iadd (8064640719/10000000000) (4600778997/5000000000) (imul_nn (8607602451/10000000000) (4329298131/5000000000) pt60.2 hd4.1 (by norm_num)) (imul_nx (-135740433/2500000000) (135740433/2500000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2971294047/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-504211073/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (8064640719/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4600778997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-105051151/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-201684333/2000000000) := imul_px (-105051151/500000000) (-201684333/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1008079609/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3253243343/10000000000) := imul_nn (1008079609/5000000000) (3253243343/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2995461341/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9317357291/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (227402761/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (10672839273/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp64 rp65 h1 h2
  have hx5r : (503754066591581271/16000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (101555532274647869/3200000000000000) := imul_nn (503754066591581271/16000000000000000) (101555532274647869/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (35907/524288) (167869/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (199/1024) (65981/524288) (by norm_num) hx5
  have hc5r : (237275737/250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1256849267/1250000000) := cos_encl2 _ (199/1024) (isub (237275737/250000000) (1256849267/1250000000) (imul_nn (608378897/625000000) (613235079/625000000) pt63.1 hd5.1 (by norm_num)) (imul_px (-30379109/1250000000) (30379109/1250000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (68105937/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1582974121/5000000000) := sin_encl2 _ (199/1024) (iadd (68105937/1000000000) (1582974121/5000000000) (imul_nn (957928729/5000000000) (965575077/5000000000) pt63.2 hd5.1 (by norm_num)) (imul_px (-154349761/1250000000) (154349761/1250000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (237275737/250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1256849267/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (68105937/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1582974121/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1898204651/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (3007086091/10000000000) := imul_nn (1898204651/10000000000) (3007086091/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (17026473/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (473419883/5000000000) := imul_nn (17026473/1250000000) (473419883/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (7889127333/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (6162221691/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (926637517/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (11619679039/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (560820713868088873/16000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (226120045016692859/6400000000000000) := imul_nn (560820713868088873/16000000000000000) (226120045016692859/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (952989/262144) (1026403/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (1933/512) (36707/262144) (by norm_num) hx6
  have hc6r : (-2221772237/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-714959739/1000000000) := cos_encl2 _ (1933/512) (isub (-2221772237/2500000000) (-714959739/1000000000) (imul_py (-8057841311/10000000000) (-7978845027/10000000000) pt66.1 hd6.1 (by norm_num)) (imul_nx (-829247637/10000000000) (829247637/10000000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7050401703/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-118393187/250000000) := sin_encl2 _ (1933/512) (iadd (-7050401703/10000000000) (-118393187/250000000) (imul_py (-5922093669/10000000000) (-2932017757/5000000000) pt66.2 hd6.1 (by norm_num)) (imul_nx (-564154017/5000000000) (564154017/5000000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-2221772237/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-714959739/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7050401703/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-118393187/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-289771943/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-297899607/2500000000) := imul_px (-289771943/1250000000) (-297899607/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-919540071/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-19732179/250000000) := imul_px (-919540071/5000000000) (-19732179/250000000) hp6 hs6 (by norm_num)
  have hS6 : (5570951789/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5566422477/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2787009997/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10830391879/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (609069876654020627/16000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (306967326013616181/8000000000000000) := imul_nn (609069876654020627/16000000000000000) (306967326013616181/8000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (385615/1048576) (704945/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1065/2048) (159665/1048576) (by norm_num) hx7
  have hc7r : (391043687/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4717356021/5000000000) := cos_encl2 _ (1065/2048) (isub (391043687/500000000) (4717356021/5000000000) (imul_nn (8577491033/10000000000) (8678094749/10000000000) pt69.1 hd7.1 (by norm_num)) (imul_px (-756617293/10000000000) (756617293/10000000000) pt69.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (358996673/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6290370561/10000000000) := sin_encl2 _ (1065/2048) (iadd (358996673/1000000000) (6290370561/10000000000) (imul_nn (4911366417/10000000000) (2484485437/5000000000) pt69.2 hd7.1 (by norm_num)) (imul_px (-1321399687/10000000000) (1321399687/10000000000) pt69.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (391043687/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (4717356021/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (358996673/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (6290370561/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (558633339/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1096163673/5000000000) := imul_nn (558633339/5000000000) (1096163673/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (512851931/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1461682279/10000000000) := imul_nn (512851931/10000000000) (1461682279/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (6688218467/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (133251723/100000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (243474877/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6146037079/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-133251723/400000000) (0) hM hS7 (by norm_num)
  have e2 := imul_nn (3721076001/312500000) (30298042163/1250000000) hT hI7 (by norm_num)
  have e3 := icmul (3910433373/5000000000) (7673145711/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (123564005703/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (128865314363/5000000000) := iadd (123564005703/10000000000) (128865314363/5000000000) (iadd (115743138957/10000000000) (30298042163/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (817739211/62500000) (262755741291/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-153650927/500000000) (0) hM hI7 (by norm_num)
  have f3 := icmul (3589963517/10000000000) (10231775953/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (120606497807/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (131119398157/5000000000) := isub (120606497807/10000000000) (131119398157/5000000000) (isub (817739211/62500000) (265828759831/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-548081837/10000000000) (0) hM hr7 (by norm_num)
  have u2 := imul_nn (100326659/100000000) (360281843/125000000) hT hi7 (by norm_num)
  have hY := iadd (9484584063/10000000000) (360281843/125000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5464132347/2500000000) (21614977427/5000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-36542057/1000000000) (0) hM hi7 (by norm_num)
  have hYI := isub (5464132347/2500000000) (681177741/156250000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-398417/1024) (-97969/256) hm hsq (by norm_num)
  have hwi := imul_nn (313/32) (631/32) hT h2s (by norm_num)
  have g1 := imul_py (-852988754113/10000000000) (-1336151113/31250000) hw hr7 (by norm_num)
  have g2 := imul_nn (100326659/200000000) (360281843/125000000) hwi hi7 (by norm_num)
  have hZ := iadd (-847972421163/10000000000) (-4984322609/125000000) g1 g2 (by norm_num)
  have g3 := imul_nn (5464132347/5000000000) (21614977427/5000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-142177506971/2500000000) (-12266501667/625000000) hw hi7 (by norm_num)
  have hZI := isub (103596145683/5000000000) (305969991369/5000000000) g3 g4 (by norm_num)
  have hPR2 : (99057822207/10000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (124120681391/5000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3164855781/312500000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (51719106283/2000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (99057822207/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3164855781/312500000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (3/4) (1) (631/32) (974623/4194304) (99057822207/10000000000) (3164855781/312500000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (631/32) ≤ t) (h4 : t ≤ (159/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (631/32) ≤ t ∧ t ≤ (159/8) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (218687935466368917/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (55105200854586303/4000000000000000) := imul_nn (218687935466368917/16000000000000000) (55105200854586303/4000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (577551/524288) (634353/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2367/2048) (28401/524288) (by norm_num) hx2
  have hc2r : (1765291653/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4527932527/10000000000) := cos_encl2 _ (2367/2048) (isub (1765291653/5000000000) (4527932527/10000000000) (imul_nn (4026299827/10000000000) (2016108003/5000000000) pt30.1 hd2.1 (by norm_num)) (imul_px (-495716521/10000000000) (495716521/10000000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1783833887/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9369451259/10000000000) := sin_encl2 _ (2367/2048) (iadd (1783833887/2000000000) (9369451259/10000000000) (imul_nn (913759703/1000000000) (571938979/625000000) pt30.2 hd2.1 (by norm_num)) (imul_px (-43685519/2000000000) (43685519/2000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (1765291653/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4527932527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1783833887/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9369451259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (55165351/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2692325513/10000000000) := imul_nn (55165351/312500000) (2692325513/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2229791827/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1392777637/2500000000) := imul_nn (2229791827/5000000000) (1392777637/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (367665351/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (12692325513/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2229791827/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1392777637/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp58 rp59 h1 h2
  have hx3r : (346612177074494659/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (174679353898370841/8000000000000000) := imul_nn (346612177074494659/16000000000000000) (174679353898370841/8000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2950127/1048576) (3130385/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2969/1024) (90129/1048576) (by norm_num) hx3
  have hc3r : (-2478577697/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9466183271/10000000000) := cos_encl2 _ (2969/1024) (isub (-2478577697/2500000000) (-9466183271/10000000000) (imul_py (-4854089067/5000000000) (-386892637/400000000) pt33.1 hd3.1 (by norm_num)) (imul_px (-103066327/5000000000) (103066327/5000000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1554869203/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1616318021/5000000000) := sin_encl2 _ (2969/1024) (iadd (1554869203/10000000000) (1616318021/5000000000) (imul_nn (477864631/2000000000) (239818209/1000000000) pt33.2 hd3.1 (by norm_num)) (imul_nx (-13038343/156250000) (13038343/156250000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2478577697/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9466183271/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1554869203/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1616318021/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-13591637/31250000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3155393107/10000000000) := imul_px (-13591637/31250000) (-3155393107/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (259144759/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (283625989/2000000000) := imul_nn (259144759/5000000000) (283625989/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (231748981/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4768466203/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1244468293/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6989240493/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (437375870933031249/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (11021040170910201/400000000000000) := imul_nn (437375870933031249/16000000000000000) (11021040170910201/400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (577551/262144) (634353/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (2367/1024) (28401/262144) (by norm_num) hx4
  have hc4r : (-3773890627/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-590910753/1000000000) := cos_encl2 _ (2367/1024) (isub (-3773890627/5000000000) (-590910753/1000000000) (imul_py (-3374123409/5000000000) (-3354320983/5000000000) pt36.1 hd4.1 (by norm_num)) (imul_px (-199883609/2500000000) (199883609/2500000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (264214251/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8110894091/10000000000) := sin_encl2 _ (2367/1024) (iadd (264214251/400000000) (8110894091/10000000000) (imul_nn (7336469549/10000000000) (7379780817/10000000000) pt36.2 hd4.1 (by norm_num)) (imul_nx (-365556637/5000000000) (365556637/5000000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-3773890627/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-590910753/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (264214251/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8110894091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-2668544733/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-738638089/5000000000) := imul_px (-2668544733/10000000000) (-738638089/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1651338281/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2867635267/10000000000) := imul_nn (1651338281/10000000000) (2867635267/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4747422659/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2014914057/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6629211453/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (123210947/125000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp64 rp65 h1 h2
  have hx5r : (1015555322745328377/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (25590062807716341/800000000000000) := imul_nn (1015555322745328377/32000000000000000) (25590062807716341/800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (83871/262144) (149857/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (913/2048) (32993/262144) (by norm_num) hx5
  have hc5r : (1681703871/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4782666629/5000000000) := cos_encl2 _ (913/2048) (isub (1681703871/2000000000) (4782666629/5000000000) (imul_nn (4475597939/5000000000) (1804531347/2000000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-542676523/10000000000) (542676523/10000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (3142078883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5447381661/10000000000) := sin_encl2 _ (913/2048) (iadd (3142078883/10000000000) (5447381661/10000000000) (imul_nn (267353449/625000000) (53897567/125000000) pt39.2 hd5.1 (by norm_num)) (imul_px (-1135576301/10000000000) (1135576301/10000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1681703871/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4782666629/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (3142078883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (5447381661/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (105106423/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (715175771/2500000000) := imul_nn (105106423/625000000) (715175771/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (157103841/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (407286947/2500000000) := imul_nn (157103841/2500000000) (407286947/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (6429125427/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (682522457/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7257626817/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2871505887/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (1130600225082313351/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (56977951121480451/1600000000000000) := imul_nn (1130600225082313351/32000000000000000) (56977951121480451/1600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (4105229/1048576) (4399091/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (8305/2048) (146931/1048576) (by norm_num) hx6
  have hc6r : (-902311299/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-154368507/312500000) := cos_encl2 _ (8305/2048) (isub (-902311299/1250000000) (-154368507/312500000) (imul_py (-610912923/1000000000) (-3024576693/5000000000) pt42.1 hd6.1 (by norm_num)) (imul_nx (-554680581/5000000000) (554680581/5000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8773015549/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-872902017/1250000000) := sin_encl2 _ (8305/2048) (iadd (-8773015549/10000000000) (-872902017/1250000000) (imul_py (-7916977963/10000000000) (-3919626861/5000000000) pt42.2 hd6.1 (by norm_num)) (imul_nx (-428018793/5000000000) (428018793/5000000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-902311299/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-154368507/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8773015549/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-872902017/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-470731417/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-411648959/5000000000) := imul_px (-470731417/2500000000) (-411648959/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-91536791/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-581934123/5000000000) := imul_px (-91536791/400000000) (-581934123/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (4546199759/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5048530697/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2484603521/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5161077651/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (1227869304053313149/32000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (77349928424984109/2000000000000000) := imul_nn (1227869304053313149/32000000000000000) (77349928424984109/2000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (22007/32768) (31977/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1687/2048) (4985/32768) (by norm_num) hx7
  have hc7r : (5600103429/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (158220931/200000000) := cos_encl2 _ (1687/2048) (isub (5600103429/10000000000) (158220931/200000000) (imul_nn (6716260479/10000000000) (13589779/20000000) pt45.1 hd7.1 (by norm_num)) (imul_px (-22323141/200000000) (22323141/200000000) pt45.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1554562363/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (523160301/625000000) := sin_encl2 _ (1687/2048) (iadd (1554562363/2500000000) (523160301/625000000) (imul_nn (1450391371/2000000000) (7336857413/10000000000) pt45.2 hd7.1 (by norm_num)) (imul_px (-1033707403/10000000000) (1033707403/10000000000) pt45.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (5600103429/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (158220931/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1554562363/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (523160301/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (40000703/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1838275891/10000000000) := imul_nn (40000703/500000000) (1838275891/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (222080139/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (972526669/5000000000) := imul_nn (222080139/2500000000) (972526669/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (5346213819/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2387067457/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2928763799/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (38335027/31250000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp72 rp73 h1 h2
  have hx8r : (1312127612799386531/32000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (330631205127235593/8000000000000000) := imul_nn (1312127612799386531/32000000000000000) (330631205127235593/8000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (1732653/524288) (1903059/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7101/2048) (85203/524288) (by norm_num) hx8
  have hc8r : (-9994274669/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-441460219/500000000) := cos_encl2 _ (7101/2048) (isub (-9994274669/10000000000) (-441460219/500000000) (imul_py (-9474293771/10000000000) (-4674592639/5000000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-259990449/5000000000) (259990449/5000000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-592416797/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-808856649/5000000000) := sin_encl2 _ (7101/2048) (iadd (-592416797/1250000000) (-808856649/5000000000) (imul_py (-3199649599/10000000000) (-126295923/400000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-1539684777/10000000000) (1539684777/10000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9994274669/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-441460219/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-592416797/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-808856649/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-420207821/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-551824747/5000000000) := imul_px (-420207821/2000000000) (-551824747/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-498161557/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-202213969/10000000000) := imul_px (-498161557/5000000000) (-202213969/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1622587357/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10831687791/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1215301121/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (12064994671/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-676980487/2500000000) (0) hM hS8 (by norm_num)
  have e2 := imul_nn (47928437959/5000000000) (239791769087/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-420207821/250000000) (-551824747/625000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7634064113/1000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (46192514627/2000000000) := iadd (7634064113/1000000000) (46192514627/2000000000) (iadd (9314895397/1000000000) (239791769087/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (63990788891/10000000000) (215279794847/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-754062167/2500000000) (0) hM hI8 (by norm_num)
  have f3 := icmul (-498161557/625000000) (-202213969/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (65608500643/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (226266628427/10000000000) := isub (65608500643/10000000000) (226266628427/10000000000) (isub (63990788891/10000000000) (43659208703/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (525259777/10000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-19801921891/10000000000) (-3987406701/10000000000) hT hi8 (by norm_num)
  have hY := iadd (-19801921891/10000000000) (-865536731/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10439538053/2500000000) (-21762588459/10000000000) hT hr8 (by norm_num)
  have v2 := imul_nx (0) (249080779/10000000000) hM hi8 (by norm_num)
  have hYI := isub (-42007232991/10000000000) (-21762588459/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-25297/64) (-398161/1024) hm hsq (by norm_num)
  have hwi := imul_nn (631/64) (159/8) hT h2s (by norm_num)
  have g1 := imul_nx (429131041191/10000000000) (207617133747/2500000000) hw hr8 (by norm_num)
  have g2 := imul_px (-19801921891/10000000000) (-39874067/200000000) hwi hi8 (by norm_num)
  have hZ := iadd (4093291193/100000000) (414237415819/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-10439538053/2500000000) (-10881294229/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (78626675889/10000000000) (196906139179/5000000000) hw hi8 (by norm_num)
  have hZI := isub (-43557043057/1000000000) (-44753985059/5000000000) g3 g4 (by norm_num)
  have hPR2 : (2572986237/312500000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (62373370061/2500000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (35976301443/5000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (49267574047/2000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2572986237/312500000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (35976301443/5000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (3/4) (1) (159/8) (1763489/8388608) (2572986237/312500000) (35976301443/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (159/8) ≤ t) (h4 : t ≤ (1277/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (159/8) ≤ t ∧ t ≤ (1277/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (55105200854441613/4000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (442574474788092509/32000000000000000) := imul_nn (55105200854441613/4000000000000000) (442574474788092509/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1268303/1048576) (1325489/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2533/2048) (28593/1048576) (by norm_num) hx2
  have hc2r : (1509610269/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (707134649/2000000000) := cos_encl2 _ (2533/2048) (isub (1509610269/5000000000) (707134649/2000000000) (imul_nn (409604691/1250000000) (655611251/2000000000) pt74.1 hd2.1 (by norm_num)) (imul_px (-25761699/1000000000) (25761699/1000000000) pt74.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9354552103/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9536839271/10000000000) := sin_encl2 _ (2533/2048) (iadd (9354552103/10000000000) (9536839271/10000000000) (imul_nn (1888787897/2000000000) (9447451889/10000000000) pt74.2 hd2.1 (by norm_num)) (imul_px (-44693691/5000000000) (44693691/5000000000) pt74.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (1509610269/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (707134649/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9354552103/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9536839271/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (1957721829/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1250049559/5000000000) := imul_nn (1957721829/10000000000) (1250049559/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (3032837553/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (674356531/1000000000) := imul_nn (3032837553/5000000000) (674356531/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (11957721829/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6250049559/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3032837553/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (674356531/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (87339676949040651/4000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1402927892630311723/64000000000000000) := imul_nn (87339676949040651/4000000000000000) (1402927892630311723/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1565189/524288) (1610235/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (3101/1024) (22523/524288) (by norm_num) hx3
  have hc3r : (-1996894473/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1975638039/2000000000) := cos_encl2 _ (3101/1024) (isub (-1996894473/2000000000) (-1975638039/2000000000) (imul_py (-9935915449/10000000000) (-9926747111/10000000000) pt75.1 hd3.1 (by norm_num)) (imul_px (-12139229/2500000000) (12139229/2500000000) pt75.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (702420611/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (778570909/5000000000) := sin_encl2 _ (3101/1024) (iadd (702420611/10000000000) (778570909/5000000000) (imul_nn (564629861/5000000000) (1130302707/10000000000) pt75.2 hd3.1 (by norm_num)) (imul_nx (-426839111/10000000000) (426839111/10000000000) pt75.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1996894473/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1975638039/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (702420611/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (778570909/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-576453949/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4971374113/10000000000) := imul_px (-576453949/1000000000) (-4971374113/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (353505609/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (899016511/10000000000) := imul_nn (353505609/10000000000) (899016511/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (6193182339/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1505745001/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1283836143/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7642581821/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (110210401708957161/4000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (88514894957561803/3200000000000000) := imul_nn (110210401708957161/4000000000000000) (88514894957561803/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2537403/1048576) (2651205/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (5067/2048) (56901/1048576) (by norm_num) hx4
  have hc4r : (-4094897253/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-469151721/625000000) := cos_encl2 _ (5067/2048) (isub (-4094897253/5000000000) (-469151721/625000000) (imul_py (-7853892847/10000000000) (-1568465839/2000000000) pt76.1 hd4.1 (by norm_num)) (imul_px (-335901659/10000000000) (335901659/10000000000) pt76.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1438679013/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6616213251/10000000000) := sin_encl2 _ (5067/2048) (iadd (1438679013/2500000000) (6616213251/10000000000) (imul_nn (6180907723/10000000000) (309501079/500000000) pt76.2 hd4.1 (by norm_num)) (imul_nx (-426191671/10000000000) (426191671/10000000000) pt76.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4094897253/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-469151721/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1438679013/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (6616213251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-409489823/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-3156062931/10000000000) := imul_px (-409489823/1000000000) (-3156062931/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2419559227/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (661621483/2000000000) := imul_nn (2419559227/10000000000) (661621483/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2098284109/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2186331037/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (4419369971/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2737672309/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (255900628076873553/8000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (205525221417948223/6400000000000000) := imul_nn (255900628076873553/8000000000000000) (205525221417948223/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (74927/131072) (91473/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (325/512) (8273/131072) (by norm_num) hx5
  have hc5r : (3830892563/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (131662337/156250000) := cos_encl2 _ (325/512) (isub (3830892563/5000000000) (131662337/156250000) (imul_nn (803606769/1000000000) (2013026751/2500000000) pt77.1 hd5.1 (by norm_num)) (imul_px (-93570641/2500000000) (93570641/2500000000) pt77.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (338115211/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6438120831/10000000000) := sin_encl2 _ (325/512) (iadd (338115211/625000000) (6438120831/10000000000) (imul_nn (5918076113/10000000000) (2964944047/5000000000) pt77.2 hd5.1 (by norm_num)) (imul_px (-508232737/10000000000) (508232737/10000000000) pt77.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (3830892563/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (131662337/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (338115211/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (6438120831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (87563593/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1884198719/5000000000) := imul_nn (87563593/312500000) (1884198719/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (989232281/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1439608141/5000000000) := imul_nn (989232281/5000000000) (1439608141/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (980063817/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1017632439/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1352150563/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (6914952759/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (284889755607112239/8000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (457615368441072553/12800000000000000) := imul_nn (284889755607112239/8000000000000000) (457615368441072553/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (274923/65536) (284117/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (8735/2048) (4597/65536) (by norm_num) hx6
  have hc6r : (-1239337121/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3681805723/10000000000) := cos_encl2 _ (8735/2048) (isub (-1239337121/2500000000) (-3681805723/10000000000) (imul_py (-2162448511/5000000000) (-862851437/2000000000) pt78.1 hd6.1 (by norm_num)) (imul_nx (-316225731/5000000000) (316225731/5000000000) pt78.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1863951427/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8690838783/10000000000) := sin_encl2 _ (8735/2048) (iadd (-1863951427/2000000000) (-8690838783/10000000000) (imul_py (-2254097183/2500000000) (-4497103593/5000000000) pt78.2 hd6.1 (by norm_num)) (imul_nx (-303368403/10000000000) (303368403/10000000000) pt78.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1239337121/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3681805723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1863951427/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8690838783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-2023829709/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-150184857/1250000000) := imul_px (-2023829709/10000000000) (-150184857/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-475597021/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-709017519/2500000000) := imul_px (-475597021/1250000000) (-709017519/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (89890293/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (433723791/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (438276771/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5496917721/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (309399713699646261/8000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (621231815086193127/16000000000000000) := imul_nn (309399713699646261/8000000000000000) (621231815086193127/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1023023/1048576) (1182673/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1077/1024) (79825/1048576) (by norm_num) hx7
  have hc7r : (1071268211/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2810731837/5000000000) := cos_encl2 _ (1077/1024) (isub (1071268211/2500000000) (2810731837/5000000000) (imul_nn (309130087/625000000) (2480227563/5000000000) pt79.1 hd7.1 (by norm_num)) (imul_px (-165252137/2500000000) (165252137/2500000000) pt79.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1035022509/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2265147511/2500000000) := sin_encl2 _ (1077/1024) (iadd (1035022509/1250000000) (2265147511/2500000000) (imul_nn (8657804899/10000000000) (8682965217/10000000000) pt79.2 hd7.1 (by norm_num)) (imul_px (-377624827/10000000000) (377624827/10000000000) pt79.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1071268211/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2810731837/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1035022509/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2265147511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1269906377/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1062357179/5000000000) := imul_nn (1269906377/10000000000) (1062357179/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2453879749/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (856145609/2500000000) := imul_nn (2453879749/10000000000) (856145609/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (4146395753/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4532147507/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1893261617/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (7209208939/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (330631205126945259/8000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2655446848726288379/64000000000000000) := imul_nn (330631205126945259/8000000000000000) (2655446848726288379/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (1902967/524288) (1988233/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (475/128) (42633/524288) (by norm_num) hx8
  have hc8r : (-4430450959/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1591267731/2000000000) := cos_encl2 _ (475/128) (isub (-4430450959/5000000000) (-1591267731/2000000000) (imul_py (-2105635841/2500000000) (-8394697209/10000000000) pt80.1 hd8.1 (by norm_num)) (imul_nx (-219179277/5000000000) (219179277/5000000000) pt80.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3037845537/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1172023329/2500000000) := sin_encl2 _ (475/128) (iadd (-3037845537/5000000000) (-1172023329/2500000000) (imul_py (-2695401793/5000000000) (-1343245201/2500000000) pt80.2 hd8.1 (by norm_num)) (imul_nx (-10701367/156250000) (10701367/156250000) pt80.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4430450959/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1591267731/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3037845537/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1172023329/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-195800199/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-216911081/1000000000) := imul_px (-195800199/625000000) (-216911081/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-16781891/78125000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-7988123/62500000) := imul_px (-16781891/78125000) (-7988123/62500000) hp8 hs8 (by norm_num)
  have hS8 : (1013592569/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1723796051/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7318226037/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6570159099/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (87339676949077539/2000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2805855785259490747/64000000000000000) := imul_nn (87339676949077539/2000000000000000) (2805855785259490747/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 6 (1565189/262144) (1610235/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (3101/512) (22523/262144) (by norm_num) hx9
  have hc9r : (4757766713/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (248436653/250000000) := cos_encl2 _ (3101/512) (isub (4757766713/5000000000) (248436653/250000000) (imul_nn (9708516387/10000000000) (9744483159/10000000000) pt81.1 hd9.1 (by norm_num)) (imul_nx (-192982961/10000000000) (192982961/10000000000) pt81.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1541674543/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-700298683/5000000000) := sin_encl2 _ (3101/512) (iadd (-1541674543/5000000000) (-700298683/5000000000) (imul_py (-89844737/400000000) (-2237828027/10000000000) pt81.2 hd9.1 (by norm_num)) (imul_px (-837230661/10000000000) (837230661/10000000000) pt81.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4757766713/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (248436653/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1541674543/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-700298683/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2410079407/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (3312490287/10000000000) := imul_nn (2410079407/10000000000) (3312490287/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1027783519/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-354741107/10000000000) := imul_px (-1027783519/10000000000) (-354741107/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (427958997/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (10207674491/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3145221259/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (12785577091/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (36611102978590449/800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1470200581877267913/32000000000000000) := imul_nn (36611102978590449/800000000000000) (1470200581877267913/32000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (934059/524288) (1028437/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (3833/2048) (47189/524288) (by norm_num) hx10
  have hc10r : (-955589247/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-261382129/1250000000) := cos_encl2 _ (3833/2048) (isub (-955589247/2500000000) (-261382129/1250000000) (imul_py (-740676819/2500000000) (-368838343/1250000000) pt82.1 hd10.1 (by norm_num)) (imul_px (-53728107/625000000) (53728107/625000000) pt82.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2311423051/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (306803159/312500000) := sin_encl2 _ (3833/2048) (iadd (2311423051/2500000000) (306803159/312500000) (imul_nn (594522079/625000000) (2387760007/2500000000) pt82.2 hd10.1 (by norm_num)) (imul_nx (-13333053/500000000) (13333053/500000000) pt82.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-955589247/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-261382129/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2311423051/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (306803159/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1208735973/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-247933703/5000000000) := imul_px (-1208735973/10000000000) (-247933703/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1096248773/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (24837049/80000000) := imul_nn (1096248773/5000000000) (24837049/80000000) hp10 hs10 (by norm_num)
  have hS10 : (2214936003/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1942361417/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (265091877/312500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1986276027/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (190632674187396003/4000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (3062112263364658851/64000000000000000) := imul_nn (190632674187396003/4000000000000000) (3062112263364658851/64000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (963601/262144) (1012719/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (965/256) (24559/262144) (by norm_num) hx11
  have hc11r : (-2160695513/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7506509929/10000000000) := cos_encl2 _ (965/256) (isub (-2160695513/2500000000) (-7506509929/10000000000) (imul_py (-4046201279/5000000000) (-8056889423/10000000000) pt83.1 hd11.1 (by norm_num)) (imul_nx (-275189747/5000000000) (275189747/5000000000) pt83.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-1326583263/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5090859223/10000000000) := sin_encl2 _ (965/256) (iadd (-1326583263/2000000000) (-5090859223/10000000000) (imul_py (-2937389183/5000000000) (-1462249293/2500000000) pt83.2 hd11.1 (by norm_num)) (imul_nx (-758137949/10000000000) (758137949/10000000000) pt83.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2160695513/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-7506509929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-1326583263/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5090859223/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-651474473/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-104820773/625000000) := imul_px (-651474473/2500000000) (-104820773/625000000) hp11 hc11 (by norm_num)
  have hi11 : (-999950163/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-568709351/5000000000) := imul_px (-999950163/5000000000) (-568709351/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-390961889/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (8034674717/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3241519869/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7376394757/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp85 rp86 h1 h2
  have hx12r : (395100157316143017/8000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3173225791780416361/64000000000000000) := imul_nn (395100157316143017/8000000000000000) (3173225791780416361/64000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 7 (5667781/1048576) (5871675/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (11269/2048) (101947/1048576) (by norm_num) hx12
  have hc12r : (638605469/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1947043433/2500000000) := cos_encl2 _ (11269/2048) (isub (638605469/1000000000) (1947043433/2500000000) (imul_nn (707032671/1000000000) (443993857/625000000) pt84.1 hd12.1 (by norm_num)) (imul_nx (-34213601/500000000) (34213601/500000000) pt84.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-7728752153/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1578536353/2500000000) := sin_encl2 _ (11269/2048) (iadd (-7728752153/10000000000) (-1578536353/2500000000) (imul_py (-7038080739/10000000000) (-3502408413/5000000000) pt84.2 hd12.1 (by norm_num)) (imul_px (-345335707/5000000000) (345335707/5000000000) pt84.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (638605469/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (1947043433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-7728752153/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1578536353/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (270255177/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (2248253453/10000000000) := imul_nn (270255177/2000000000) (2248253453/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-223109991/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-10437969/78125000) := imul_px (-223109991/1000000000) (-10437969/78125000) hp12 hs12 (by norm_num)
  have hS12 : (240078499/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1028292817/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1062984957/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6708364741/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp88 rp89 h1 h2
  have hx13r : (407826947836235241/8000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (327544032947952311/6400000000000000) := imul_nn (407826947836235241/8000000000000000) (327544032947952311/6400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (747313/1048576) (957647/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1665/2048) (105167/1048576) (by norm_num) hx13
  have hc13r : (6110252627/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (7601797393/10000000000) := cos_encl2 _ (1665/2048) (isub (6110252627/10000000000) (7601797393/10000000000) (imul_nn (6838740181/10000000000) (6873309839/10000000000) pt87.1 hd13.1 (by norm_num)) (imul_px (-364243777/5000000000) (364243777/5000000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (3268776301/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (7952802597/10000000000) := sin_encl2 _ (1665/2048) (iadd (3268776301/5000000000) (7952802597/10000000000) (imul_nn (903363959/1250000000) (7263443527/10000000000) pt87.2 hd13.1 (by norm_num)) (imul_px (-68935907/1000000000) (68935907/1000000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (6110252627/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (7601797393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (3268776301/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (7952802597/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (1229827567/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (32943131/156250000) := imul_nn (1229827567/10000000000) (32943131/156250000) hp13 hc13 (by norm_num)
  have hi13 : (1315831423/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (551427941/2500000000) := imul_nn (1315831423/10000000000) (551427941/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (2190141563/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (6195644277/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (5567771251/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (7811220623/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp91 rp92 h1 h2
  have hx14r : (5245126442608461/100000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (421259526239978263/8000000000000000) := imul_nn (5245126442608461/100000000000000) (421259526239978263/8000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 8 (143247/65536) (156785/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (293/128) (6769/65536) (by norm_num) hx14
  have hc14r : (-7358497127/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5768003991/10000000000) := cos_encl2 _ (293/128) (isub (-7358497127/10000000000) (-5768003991/10000000000) (imul_py (-6580801807/10000000000) (-6545699311/10000000000) pt90.1 hd14.1 (by norm_num)) (imul_px (-19442383/250000000) (19442383/250000000) pt90.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (6809606177/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (8209188161/10000000000) := sin_encl2 _ (293/128) (iadd (6809606177/10000000000) (8209188161/10000000000) (imul_nn (1872328941/2500000000) (3764739287/5000000000) pt90.2 hd14.1 (by norm_num)) (imul_nx (-679709587/10000000000) (679709587/10000000000) pt90.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-7358497127/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-5768003991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (6809606177/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (8209188161/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-1966642141/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-138549569/1250000000) := imul_px (-1966642141/10000000000) (-138549569/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (1308553881/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1096999503/5000000000) := imul_nn (1308553881/10000000000) (1096999503/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (111749711/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (5641446001/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1719081283/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (4454110063/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp94 rp95 h1 h2
  have hx15r : (430579981975102089/8000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (13508516042221343/250000000000000) := imul_nn (430579981975102089/8000000000000000) (13508516042221343/250000000000000) hT hL15 (by norm_num)
  have hx15 := ared 8 (466171/131072) (493957/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (7501/2048) (13893/131072) (by norm_num) hx15
  have hc15r : (-9200786927/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1012109877/1250000000) := cos_encl2 _ (7501/2048) (isub (-9200786927/10000000000) (-1012109877/1250000000) (imul_py (-8673193757/10000000000) (-4312236093/5000000000) pt93.1 hd15.1 (by norm_num)) (imul_nx (-52759317/1000000000) (52759317/1000000000) pt93.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-5896837193/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4030242587/10000000000) := sin_encl2 _ (7501/2048) (iadd (-5896837193/10000000000) (-4030242587/10000000000) (imul_py (-2488760237/5000000000) (-2474779653/5000000000) pt93.2 hd15.1 (by norm_num)) (imul_nx (-919316719/10000000000) (919316719/10000000000) pt93.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-9200786927/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1012109877/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-5896837193/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4030242587/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-2375634317/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-745126969/5000000000) := imul_px (-2375634317/10000000000) (-745126969/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-19031971/125000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-741777773/10000000000) := imul_px (-19031971/125000000) (-741777773/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-430426979/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (612039879/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (1338441863/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (17074662479/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp97 rp98 h1 h2
  have hx16r : (220420803417987939/4000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (885148949575335813/16000000000000000) := imul_nn (220420803417987939/4000000000000000) (885148949575335813/16000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 8 (2537403/524288) (2651205/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (5067/1024) (56901/524288) (by norm_num) hx16
  have hc16r : (1267710429/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (423997603/1250000000) := cos_encl2 _ (5067/1024) (isub (1267710429/10000000000) (423997603/1250000000) (imul_nn (580741171/2500000000) (2336726569/10000000000) pt96.1 hd16.1 (by norm_num)) (imul_nx (-211050851/2000000000) (211050851/2000000000) pt96.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-249418957/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1882456961/2000000000) := sin_encl2 _ (5067/1024) (iadd (-249418957/250000000) (-1882456961/2000000000) (imul_py (-9723153241/10000000000) (-2416472461/2500000000) pt96.2 hd16.1 (by norm_num)) (imul_px (-253605039/10000000000) (253605039/10000000000) pt96.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1267710429/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (423997603/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-249418957/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1882456961/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (28012681/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (847995611/10000000000) := imul_nn (28012681/1250000000) (847995611/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-62354769/250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-1663871031/10000000000) := imul_px (-62354769/250000000) (-1663871031/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1928033447/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (425625347/400000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (714894173/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1926348931/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (-2660158419/5000000000) (241004181/2500000000) hM hS16 (by norm_num)
  have e2 := imul_nn (56834086753/10000000000) (307493448111/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (28012681/78125000) (847995611/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (55099393083/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (322025394611/10000000000) := iadd (55099393083/10000000000) (322025394611/10000000000) (iadd (10302753983/2000000000) (61691492967/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-38470292373/10000000000) (212313893797/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-1926348931/2500000000) (-1072341259/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (-62354769/15625000) (-1663871031/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (-5388007309/5000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (259926341681/10000000000) := isub (-5388007309/5000000000) (259926341681/10000000000) (isub (-18698975557/5000000000) (220019289521/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-211998903/5000000000) (-84038043/10000000000) hM hr16 (by norm_num)
  have u2 := imul_px (-49766900009/10000000000) (-33069436741/10000000000) hT hi16 (by norm_num)
  have hY := iadd (-10038179563/2000000000) (-1036046087/312500000) u1 u2 (by norm_num)
  have v1 := imul_nn (4454016279/10000000000) (8460081213/5000000000) hT hr16 (by norm_num)
  have v2 := imul_nx (155987909/2500000000) (62354769/500000000) hM hi16 (by norm_num)
  have hYI := isub (3206920899/10000000000) (1629621079/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-3984396972657/10000000000) (-25293/64) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1277/256) hT h2s (by norm_num)
  have g1 := imul_py (-33787511453/1000000000) (-44282796283/5000000000) hw hr16 (by norm_num)
  have g2 := imul_px (-12441725003/10000000000) (0) hwi hi16 (by norm_num)
  have hZ := iadd (-350316839533/10000000000) (-44282796283/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (4230040607/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_nx (82195878881/1250000000) (496892305669/5000000000) hw hi16 (by norm_num)
  have hZI := isub (-496892305669/5000000000) (-653336990441/10000000000) g3 g4 (by norm_num)
  have hPR2 : (34925781801/5000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (43332445549/1250000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-24100081531/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (254920084407/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (34925781801/5000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 16 σ t (1/2) (5/8) (1277/64) (2097153/8388608) (34925781801/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1277/64) ≤ t) (h4 : t ≤ (641/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1277/64) ≤ t ∧ t ≤ (641/32) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp100 rp101 h1 h2
  have hx2r : (442574474786930439/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (222153671369747297/16000000000000000) := imul_nn (442574474786930439/32000000000000000) (222153671369747297/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (10353/8192) (10799/8192) hx2r (by norm_num)
  have hd2 := dtrig _ (661/512) (223/8192) (by norm_num) hx2
  have hc2r : (2498793771/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3023080767/10000000000) := cos_encl2 _ (661/512) (isub (2498793771/10000000000) (3023080767/10000000000) (imul_nn (86263303/312500000) (1380724421/5000000000) pt99.1 hd2.1 (by norm_num)) (imul_px (-10465277/400000000) (10465277/400000000) pt99.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9532427887/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9686331471/10000000000) := sin_encl2 _ (661/512) (iadd (9532427887/10000000000) (9686331471/10000000000) (imul_nn (9607599163/10000000000) (1922232039/2000000000) pt99.2 hd2.1 (by norm_num)) (imul_px (-18792819/2500000000) (18792819/2500000000) pt99.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (2498793771/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3023080767/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9532427887/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9686331471/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (423000557/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (427528283/2000000000) := imul_nn (423000557/2500000000) (427528283/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (3227335007/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (6849272283/10000000000) := imul_nn (3227335007/5000000000) (6849272283/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2923000557/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2427528283/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3227335007/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (6849272283/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp103 rp104 h1 h2
  have hx3r : (701463946313993153/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (704210477036828359/32000000000000000) := imul_nn (701463946313993153/32000000000000000) (704210477036828359/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (402547/131072) (413837/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (3189/1024) (5645/131072) (by norm_num) hx3
  have hc3r : (-200160707/200000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9975222409/10000000000) := cos_encl2 _ (3189/1024) (isub (-200160707/200000000) (-9975222409/10000000000) (imul_py (-1999252853/2000000000) (-4993496747/5000000000) pt102.1 hd3.1 (by norm_num)) (imul_px (-2354217/2000000000) (2354217/2000000000) pt102.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-157457539/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (703832803/10000000000) := sin_encl2 _ (3189/1024) (iadd (-157457539/10000000000) (703832803/10000000000) (imul_nn (68265223/2500000000) (68328593/2500000000) pt102.2 hd3.1 (by norm_num)) (imul_nx (-430518431/10000000000) (430518431/10000000000) pt102.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-200160707/200000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9975222409/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-157457539/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (703832803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-577814359/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5377021583/10000000000) := imul_px (-577814359/1000000000) (-5377021583/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-4545409/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (406358177/10000000000) := imul_px (-4545409/500000000) (406358177/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2956929319/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (845077479/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3181880917/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (362781523/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp106 rp107 h1 h2
  have hx4r : (885148949574454683/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (44430734273920999/1600000000000000) := imul_nn (885148949574454683/32000000000000000) (44430734273920999/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (331371/131072) (345621/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (5289/2048) (7125/131072) (by norm_num) hx4
  have hc4r : (-8765793729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8176622859/10000000000) := cos_encl2 _ (5289/2048) (isub (-8765793729/10000000000) (-8176622859/10000000000) (imul_py (-8477470917/10000000000) (-8464945671/10000000000) pt105.1 hd4.1 (by norm_num)) (imul_px (-72080703/2500000000) (72080703/2500000000) pt105.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (604417451/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (288241861/500000000) := sin_encl2 _ (5289/2048) (iadd (604417451/1250000000) (288241861/500000000) (imul_nn (5296170147/10000000000) (5304006681/10000000000) pt105.2 hd4.1 (by norm_num)) (imul_nx (-460830539/10000000000) (460830539/10000000000) pt105.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-8765793729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8176622859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (604417451/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (288241861/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-438289791/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-749799383/2000000000) := imul_px (-438289791/1000000000) (-749799383/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1108506139/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1441209649/5000000000) := imul_nn (1108506139/5000000000) (1441209649/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (191370091/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3011622917/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (268149191/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5069024879/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp109 rp110 h1 h2
  have hx5r : (2055252214177154259/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (103164970187082859/3200000000000000) := imul_nn (2055252214177154259/64000000000000000) (103164970187082859/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (365625/524288) (431559/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1557/2048) (32967/524288) (by norm_num) hx5
  have hc5r : (6798978191/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (191997929/250000000) := cos_encl2 _ (1557/2048) (isub (6798978191/10000000000) (191997929/250000000) (imul_nn (7232284691/10000000000) (362330533/500000000) pt108.1 hd5.1 (by norm_num)) (imul_px (-866613/20000000) (866613/20000000) pt108.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (3210883931/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7346718341/10000000000) := sin_encl2 _ (1557/2048) (iadd (3210883931/5000000000) (7346718341/10000000000) (imul_nn (687743157/1000000000) (6891054633/10000000000) pt108.2 hd5.1 (by norm_num)) (imul_px (-113915927/2500000000) (113915927/2500000000) pt108.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (6798978191/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (191997929/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (3210883931/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (7346718341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (2749621/10000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (3434564699/10000000000) := imul_nn (2749621/10000000) (3434564699/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1298535403/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3285553599/10000000000) := imul_nn (1298535403/5000000000) (3285553599/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (133768179/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (201443363/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5588922459/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (13423603357/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp112 rp113 h1 h2
  have hx6r : (2288076842203033517/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (229703563955150749/6400000000000000) := imul_nn (2288076842203033517/64000000000000000) (229703563955150749/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (1136465/262144) (1173167/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (4511/1024) (18351/262144) (by norm_num) hx6
  have hc6r : (-3690384187/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174208291/5000000000) := cos_encl2 _ (4511/1024) (isub (-3690384187/10000000000) (-1174208291/5000000000) (imul_py (-3023104059/10000000000) (-301569671/1000000000) pt111.1 hd6.1 (by norm_num)) (imul_nx (-2606563/39062500) (2606563/39062500) pt111.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9743723249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2324277871/2500000000) := sin_encl2 _ (4511/1024) (iadd (-9743723249/10000000000) (-2324277871/2500000000) (imul_py (-1906419071/2000000000) (-4754369689/5000000000) pt111.2 hd6.1 (by norm_num)) (imul_nx (-105813947/5000000000) (105813947/5000000000) pt111.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-3690384187/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1174208291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9743723249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2324277871/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1506593531/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-171433183/2000000000) := imul_px (-1506593531/10000000000) (-171433183/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1988929833/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-3393421397/10000000000) := imul_px (-1988929833/5000000000) (-3393421397/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2773988197/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5589021701/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1799996313/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (250754549/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp115 rp116 h1 h2
  have hx7r : (2484927260342441983/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (311832101386256691/8000000000000000) := imul_nn (2484927260342441983/64000000000000000) (311832101386256691/8000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1182659/1048576) (1342525/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1233/1024) (79933/1048576) (by norm_num) hx7
  have hc7r : (572656199/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4296939837/10000000000) := cos_encl2 _ (1233/1024) (isub (572656199/2000000000) (4296939837/10000000000) (imul_nn (142996073/400000000) (3585319007/10000000000) pt114.1 hd7.1 (by norm_num)) (imul_px (-71162083/1000000000) (71162083/1000000000) pt114.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9034742259/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2402120949/2500000000) := sin_encl2 _ (1233/1024) (iadd (9034742259/10000000000) (2402120949/2500000000) (imul_nn (1163506413/1250000000) (9335174751/10000000000) pt114.2 hd7.1 (by norm_num)) (imul_px (-54661809/2000000000) (54661809/2000000000) pt114.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (572656199/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (4296939837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9034742259/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2402120949/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (958288233/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (324818243/2000000000) := imul_nn (958288233/10000000000) (324818243/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3023764421/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3631666887/10000000000) := imul_nn (3023764421/10000000000) (3631666887/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (373227643/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1803278229/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (10223749673/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13661848847/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp118 rp119 h1 h2
  have hx8r : (2655446848723956577/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1332922028217346007/32000000000000000) := imul_nn (2655446848723956577/64000000000000000) (1332922028217346007/32000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (994113/262144) (1036735/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7933/2048) (21311/262144) (by norm_num) hx8
  have hc8r : (-7982083497/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6870887541/10000000000) := cos_encl2 _ (7933/2048) (isub (-7982083497/10000000000) (-6870887541/10000000000) (imul_py (-7438776013/10000000000) (-296567801/400000000) pt117.1 hd8.1 (by norm_num)) (imul_nx (-135826871/2500000000) (135826871/2500000000) pt117.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1821973547/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60563393/100000000) := sin_encl2 _ (7933/2048) (iadd (-1821973547/2500000000) (-60563393/100000000) (imul_py (-835394849/1250000000) (-832634337/1250000000) pt117.2 hd8.1 (by norm_num)) (imul_nx (-151183849/2500000000) (151183849/2500000000) pt117.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7982083497/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6870887541/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1821973547/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-60563393/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1411046913/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-426633089/2000000000) := imul_px (-1411046913/5000000000) (-426633089/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2576660743/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-940138639/5000000000) := imul_px (-2576660743/10000000000) (-940138639/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (227545651/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5079947471/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (764708893/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (11781571569/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp121 rp122 h1 h2
  have hx9r : (701463946314289417/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1408420954073088151/32000000000000000) := imul_nn (701463946314289417/16000000000000000) (1408420954073088151/32000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 6 (6440357/1048576) (6620763/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (12755/2048) (90203/1048576) (by norm_num) hx9
  have hc9r : (9900422047/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (125402713/125000000) := cos_encl2 _ (12755/2048) (isub (9900422047/10000000000) (125402713/125000000) (imul_nn (1989569447/2000000000) (2496197963/2500000000) pt120.1 hd9.1 (by norm_num)) (imul_nx (-11856297/2500000000) (11856297/2500000000) pt120.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-352558641/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (77418611/2500000000) := sin_encl2 _ (12755/2048) (iadd (-352558641/2500000000) (77418611/2500000000) (imul_py (-55129999/1000000000) (-54926013/1000000000) pt120.2 hd9.1 (by norm_num)) (imul_px (-429467287/5000000000) (429467287/5000000000) pt120.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (9900422047/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (125402713/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-352558641/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (77418611/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2876683223/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1672036971/5000000000) := imul_nn (2876683223/10000000000) (1672036971/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-470078413/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (3225777/312500000) := imul_px (-470078413/10000000000) (3225777/312500000) hp9 hs9 (by norm_num)
  have hS9 : (3786865827/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8424021413/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7177010517/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (11884796433/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp124 rp125 h1 h2
  have hx10r : (294040116375220147/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (737978522304877629/16000000000000000) := imul_nn (294040116375220147/6400000000000000) (737978522304877629/16000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2056435/1048576) (2245389/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (4201/2048) (94477/1048576) (by norm_num) hx10
  have hc10r : (-5420976549/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3804239731/10000000000) := cos_encl2 _ (4201/2048) (isub (-5420976549/10000000000) (-3804239731/10000000000) (imul_py (-2310994269/5000000000) (-2301613871/5000000000) pt123.1 hd10.1 (by norm_num)) (imul_px (-798988011/10000000000) (798988011/10000000000) pt123.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (262978939/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9284205577/10000000000) := sin_encl2 _ (4201/2048) (iadd (262978939/312500000) (9284205577/10000000000) (imul_nn (8831768549/10000000000) (2216940769/2500000000) pt123.2 hd10.1 (by norm_num)) (imul_nx (-416442501/10000000000) (416442501/10000000000) pt123.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-5420976549/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3804239731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (262978939/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (9284205577/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-17142641/100000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1041759849/10000000000) := imul_px (-17142641/100000000) (-1041759849/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1152234009/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2935924953/10000000000) := imul_nn (1152234009/5000000000) (2935924953/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2072601727/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1845565391/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1896295707/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7410360693/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1845565391/5000000000) (-181352651/2000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (189185126393/10000000000) (9277424227/312500000) hT hI10 (by norm_num)
  have e3 := icmul (-17142641/10000000) (-1041759849/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (168351354611/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (285553213519/10000000000) := iadd (168351354611/10000000000) (285553213519/10000000000) (iadd (185493995611/10000000000) (295970812009/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20677440667/5000000000) (73937963477/5000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-7410360693/10000000000) (-4148146859/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (1152234009/500000000) (2935924953/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (16143778663/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (132241607467/10000000000) := isub (16143778663/10000000000) (132241607467/10000000000) (isub (45503028193/10000000000) (155286287647/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (455769933/10000000000) (17142641/200000000) hM hr10 (by norm_num)
  have u2 := imul_nn (45981338421/10000000000) (11762049343/2000000000) hT hi10 (by norm_num)
  have hY := iadd (23218554177/5000000000) (11933475753/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-17169426377/5000000000) (-20786364487/10000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-1467962477/10000000000) (-1008204757/10000000000) hM hi10 (by norm_num)
  have hYI := isub (-33330647997/10000000000) (-1931840201/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-411169/1024) (-248966217041/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (641/256) hT h2s (by norm_num)
  have g1 := imul_nx (414980813873/10000000000) (68833228099/1000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (0) (183782021/250000000) hwi hi10 (by norm_num)
  have hZ := iadd (414980813873/10000000000) (69568356183/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-858471319/2000000000) (0) hwi hr10 (by norm_num)
  have g4 := imul_py (-1178868483399/10000000000) (-917975495573/10000000000) hw hi10 (by norm_num)
  have hZI := isub (456841569489/5000000000) (1178868483399/10000000000) g3 g4 (by norm_num)
  have hPR2 : (35493959669/2500000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (134066011179/5000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (16708502913/5000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (31746167099/2000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (35493959669/2500000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (16708502913/5000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (1/2) (9/16) (641/32) (331589/1048576) (35493959669/2500000000) (16708502913/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1277/64) ≤ t) (h4 : t ≤ (641/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1277/64) ≤ t ∧ t ≤ (641/32) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp126 rp127 h1 h2
  have hx2r : (442574474786930439/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (222153671369747297/16000000000000000) := imul_nn (442574474786930439/32000000000000000) (222153671369747297/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (10353/8192) (10799/8192) hx2r (by norm_num)
  have hd2 := dtrig _ (661/512) (223/8192) (by norm_num) hx2
  have hc2r : (2498793771/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3023080767/10000000000) := cos_encl2 _ (661/512) (isub (2498793771/10000000000) (3023080767/10000000000) (imul_nn (86263303/312500000) (1380724421/5000000000) pt99.1 hd2.1 (by norm_num)) (imul_px (-10465277/400000000) (10465277/400000000) pt99.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9532427887/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9686331471/10000000000) := sin_encl2 _ (661/512) (iadd (9532427887/10000000000) (9686331471/10000000000) (imul_nn (9607599163/10000000000) (1922232039/2000000000) pt99.2 hd2.1 (by norm_num)) (imul_px (-18792819/2500000000) (18792819/2500000000) pt99.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (2498793771/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3023080767/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9532427887/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9686331471/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (1620266903/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (81880493/400000000) := imul_nn (1620266903/10000000000) (81880493/400000000) hp2 hc2 (by norm_num)
  have hi2 : (3090506627/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3279442633/5000000000) := imul_nn (3090506627/5000000000) (3279442633/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (11620266903/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (481880493/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3090506627/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3279442633/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp128 rp129 h1 h2
  have hx3r : (701463946313993153/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (704210477036828359/32000000000000000) := imul_nn (701463946313993153/32000000000000000) (704210477036828359/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (402547/131072) (413837/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (3189/1024) (5645/131072) (by norm_num) hx3
  have hc3r : (-200160707/200000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9975222409/10000000000) := cos_encl2 _ (3189/1024) (isub (-200160707/200000000) (-9975222409/10000000000) (imul_py (-1999252853/2000000000) (-4993496747/5000000000) pt102.1 hd3.1 (by norm_num)) (imul_px (-2354217/2000000000) (2354217/2000000000) pt102.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-157457539/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (703832803/10000000000) := sin_encl2 _ (3189/1024) (iadd (-157457539/10000000000) (703832803/10000000000) (imul_nn (68265223/2500000000) (68328593/2500000000) pt102.2 hd3.1 (by norm_num)) (imul_nx (-430518431/10000000000) (430518431/10000000000) pt102.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-200160707/200000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9975222409/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-157457539/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (703832803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5394711981/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5020207293/10000000000) := imul_px (-5394711981/10000000000) (-5020207293/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-84875607/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (379392671/10000000000) := imul_px (-84875607/10000000000) (379392671/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3112777461/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (878350629/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6096137647/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6938277937/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp130 rp131 h1 h2
  have hx4r : (885148949574454683/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (44430734273920999/1600000000000000) := imul_nn (885148949574454683/32000000000000000) (44430734273920999/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (331371/131072) (345621/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (5289/2048) (7125/131072) (by norm_num) hx4
  have hc4r : (-8765793729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8176622859/10000000000) := cos_encl2 _ (5289/2048) (isub (-8765793729/10000000000) (-8176622859/10000000000) (imul_py (-8477470917/10000000000) (-8464945671/10000000000) pt105.1 hd4.1 (by norm_num)) (imul_px (-72080703/2500000000) (72080703/2500000000) pt105.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (604417451/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (288241861/500000000) := sin_encl2 _ (5289/2048) (iadd (604417451/1250000000) (288241861/500000000) (imul_nn (5296170147/10000000000) (5304006681/10000000000) pt105.2 hd4.1 (by norm_num)) (imul_nx (-460830539/10000000000) (460830539/10000000000) pt105.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-8765793729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8176622859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (604417451/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (288241861/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-4019135477/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-3437845257/10000000000) := imul_px (-4019135477/10000000000) (-3437845257/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (101650459/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (528638079/2000000000) := imul_nn (101650459/500000000) (528638079/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (441283889/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (143558391/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (8129146827/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2395367083/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp132 rp133 h1 h2
  have hx5r : (2055252214177154259/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (103164970187082859/3200000000000000) := imul_nn (2055252214177154259/64000000000000000) (103164970187082859/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (365625/524288) (431559/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1557/2048) (32967/524288) (by norm_num) hx5
  have hc5r : (6798978191/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (191997929/250000000) := cos_encl2 _ (1557/2048) (isub (6798978191/10000000000) (191997929/250000000) (imul_nn (7232284691/10000000000) (362330533/500000000) pt108.1 hd5.1 (by norm_num)) (imul_px (-866613/20000000) (866613/20000000) pt108.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (3210883931/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7346718341/10000000000) := sin_encl2 _ (1557/2048) (iadd (3210883931/5000000000) (7346718341/10000000000) (imul_nn (687743157/1000000000) (6891054633/10000000000) pt108.2 hd5.1 (by norm_num)) (imul_px (-113915927/2500000000) (113915927/2500000000) pt108.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (6798978191/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (191997929/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (3210883931/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (7346718341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (2486492949/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (194118113/625000000) := imul_nn (2486492949/10000000000) (194118113/625000000) hp5 hc5 (by norm_num)
  have hi5 : (73391913/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2971138509/10000000000) := imul_nn (73391913/312500000) (2971138509/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2346456197/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (6694849583/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (10477688043/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (12552606841/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp134 rp135 h1 h2
  have hx6r : (2288076842203033517/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (229703563955150749/6400000000000000) := imul_nn (2288076842203033517/64000000000000000) (229703563955150749/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (1136465/262144) (1173167/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (4511/1024) (18351/262144) (by norm_num) hx6
  have hc6r : (-3690384187/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174208291/5000000000) := cos_encl2 _ (4511/1024) (isub (-3690384187/10000000000) (-1174208291/5000000000) (imul_py (-3023104059/10000000000) (-301569671/1000000000) pt111.1 hd6.1 (by norm_num)) (imul_nx (-2606563/39062500) (2606563/39062500) pt111.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9743723249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2324277871/2500000000) := sin_encl2 _ (4511/1024) (iadd (-9743723249/10000000000) (-2324277871/2500000000) (imul_py (-1906419071/2000000000) (-4754369689/5000000000) pt111.2 hd6.1 (by norm_num)) (imul_nx (-105813947/5000000000) (105813947/5000000000) pt111.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-3690384187/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1174208291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9743723249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2324277871/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-269396337/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-383177859/5000000000) := imul_px (-269396337/2000000000) (-383177859/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3556436429/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-189619641/625000000) := imul_px (-3556436429/10000000000) (-189619641/625000000) hp6 hs6 (by norm_num)
  have hS6 : (3345930709/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1185698773/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3460625807/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1903738517/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp136 rp137 h1 h2
  have hx7r : (2484927260342441983/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (311832101386256691/8000000000000000) := imul_nn (2484927260342441983/64000000000000000) (311832101386256691/8000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1182659/1048576) (1342525/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1233/1024) (79933/1048576) (by norm_num) hx7
  have hc7r : (572656199/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4296939837/10000000000) := cos_encl2 _ (1233/1024) (isub (572656199/2000000000) (4296939837/10000000000) (imul_nn (142996073/400000000) (3585319007/10000000000) pt114.1 hd7.1 (by norm_num)) (imul_px (-71162083/1000000000) (71162083/1000000000) pt114.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9034742259/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2402120949/2500000000) := sin_encl2 _ (1233/1024) (iadd (9034742259/10000000000) (2402120949/2500000000) (imul_nn (1163506413/1250000000) (9335174751/10000000000) pt114.2 hd7.1 (by norm_num)) (imul_px (-54661809/2000000000) (54661809/2000000000) pt114.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (572656199/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (4296939837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9034742259/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2402120949/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (424275027/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (287621827/2000000000) := imul_nn (424275027/5000000000) (287621827/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2677498663/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (128631527/400000000) := imul_nn (2677498663/10000000000) (128631527/400000000) hp7 hs7 (by norm_num)
  have hS7 : (4194480763/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7366603/10000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (9598750277/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (318362019/250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp138 rp139 h1 h2
  have hx8r : (2655446848723956577/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1332922028217346007/32000000000000000) := imul_nn (2655446848723956577/64000000000000000) (1332922028217346007/32000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (994113/262144) (1036735/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7933/2048) (21311/262144) (by norm_num) hx8
  have hc8r : (-7982083497/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6870887541/10000000000) := cos_encl2 _ (7933/2048) (isub (-7982083497/10000000000) (-6870887541/10000000000) (imul_py (-7438776013/10000000000) (-296567801/400000000) pt117.1 hd8.1 (by norm_num)) (imul_nx (-135826871/2500000000) (135826871/2500000000) pt117.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1821973547/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60563393/100000000) := sin_encl2 _ (7933/2048) (iadd (-1821973547/2500000000) (-60563393/100000000) (imul_py (-835394849/1250000000) (-832634337/1250000000) pt117.2 hd8.1 (by norm_num)) (imul_nx (-151183849/2500000000) (151183849/2500000000) pt117.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7982083497/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6870887541/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1821973547/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-60563393/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-99126181/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-117074237/625000000) := imul_px (-99126181/400000000) (-117074237/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-282829163/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-825560073/5000000000) := imul_px (-282829163/1250000000) (-825560073/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (858163119/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (686676901/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7336116973/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5541680307/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp140 rp141 h1 h2
  have hx9r : (701463946314289417/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1408420954073088151/32000000000000000) := imul_nn (701463946314289417/16000000000000000) (1408420954073088151/32000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 6 (6440357/1048576) (6620763/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (12755/2048) (90203/1048576) (by norm_num) hx9
  have hc9r : (9900422047/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (125402713/125000000) := cos_encl2 _ (12755/2048) (isub (9900422047/10000000000) (125402713/125000000) (imul_nn (1989569447/2000000000) (2496197963/2500000000) pt120.1 hd9.1 (by norm_num)) (imul_nx (-11856297/2500000000) (11856297/2500000000) pt120.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-352558641/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (77418611/2500000000) := sin_encl2 _ (12755/2048) (iadd (-352558641/2500000000) (77418611/2500000000) (imul_py (-55129999/1000000000) (-54926013/1000000000) pt120.2 hd9.1 (by norm_num)) (imul_px (-429467287/5000000000) (429467287/5000000000) pt120.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (9900422047/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (125402713/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-352558641/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (77418611/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1253781697/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (728745197/2500000000) := imul_nn (1253781697/5000000000) (728745197/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-409760539/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (44989809/5000000000) := imul_px (-409760539/10000000000) (44989809/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (131996551/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2102098999/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3463178217/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1396667529/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-3678673249/10000000000) (-395989653/2500000000) hM hS9 (by norm_num)
  have e2 := imul_nn (69101227861/5000000000) (223815971523/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (11284035273/5000000000) (6558706773/2500000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (157091853019/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (248466840003/10000000000) := iadd (157091853019/10000000000) (248466840003/10000000000) (iadd (134523782473/10000000000) (222232012911/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (84279797813/10000000000) (33686136459/2000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-152760511/312500000) (-1298691831/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (-3687844851/10000000000) (404908281/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (86067364913/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (88503431749/5000000000) := isub (86067364913/10000000000) (88503431749/5000000000) (isub (3475087259/400000000) (173319018647/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-255060819/2000000000) (-58771017/625000000) hM hr9 (by norm_num)
  have u2 := imul_px (-8208015797/10000000000) (14081283/78125000) hT hi9 (by norm_num)
  have hY := iadd (-2370829973/2500000000) (53879247/625000000) u1 u2 (by norm_num)
  have v1 := imul_nn (10006745169/2000000000) (5839070891/1000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (-39366083/10000000000) (44817559/2500000000) hM hi9 (by norm_num)
  have hYI := isub (49854455609/10000000000) (58430074993/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-411161/1024) (-497922668457/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (1277/512) (641/128) hT h2s (by norm_num)
  have g1 := imul_py (-585217976453/5000000000) (-249714531293/2500000000) hw hr9 (by norm_num)
  have g2 := imul_px (-41040079/200000000) (14081283/312500000) hwi hi9 (by norm_num)
  have hZ := iadd (-146560994607/1250000000) (-249601881029/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (625421573/1000000000) (3649419307/2500000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (-9032253349/2500000000) (20566107541/1250000000) hw hi9 (by norm_num)
  have hZI := isub (-79137322299/5000000000) (792604541/156250000) g3 g4 (by norm_num)
  have hPR2 : (9112778067/625000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (243963985837/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (55386821447/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (76274663637/5000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9112778067/625000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (55386821447/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (9/16) (5/8) (641/32) (4874821/16777216) (9112778067/625000000) (55386821447/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (159/8) ≤ t) (h4 : t ≤ (1277/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (159/8) ≤ t ∧ t ≤ (1277/64) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2r : (55105200854441613/4000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (442574474788092509/32000000000000000) := imul_nn (55105200854441613/4000000000000000) (442574474788092509/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1268303/1048576) (1325489/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2533/2048) (28593/1048576) (by norm_num) hx2
  have hc2r : (1509610269/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (707134649/2000000000) := cos_encl2 _ (2533/2048) (isub (1509610269/5000000000) (707134649/2000000000) (imul_nn (409604691/1250000000) (655611251/2000000000) pt74.1 hd2.1 (by norm_num)) (imul_px (-25761699/1000000000) (25761699/1000000000) pt74.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9354552103/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9536839271/10000000000) := sin_encl2 _ (2533/2048) (iadd (9354552103/10000000000) (9536839271/10000000000) (imul_nn (1888787897/2000000000) (9447451889/10000000000) pt74.2 hd2.1 (by norm_num)) (imul_px (-44693691/5000000000) (44693691/5000000000) pt74.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (1509610269/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (707134649/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9354552103/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9536839271/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (359047771/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2292600951/10000000000) := imul_nn (359047771/2000000000) (2292600951/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2781124333/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3091938263/5000000000) := imul_nn (2781124333/5000000000) (3091938263/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2359047771/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (12292600951/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2781124333/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3091938263/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp34 rp35 h1 h2
  have hx3r : (87339676949040651/4000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1402927892630311723/64000000000000000) := imul_nn (87339676949040651/4000000000000000) (1402927892630311723/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1565189/524288) (1610235/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (3101/1024) (22523/524288) (by norm_num) hx3
  have hc3r : (-1996894473/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1975638039/2000000000) := cos_encl2 _ (3101/1024) (isub (-1996894473/2000000000) (-1975638039/2000000000) (imul_py (-9935915449/10000000000) (-9926747111/10000000000) pt75.1 hd3.1 (by norm_num)) (imul_px (-12139229/2500000000) (12139229/2500000000) pt75.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (702420611/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (778570909/5000000000) := sin_encl2 _ (3101/1024) (iadd (702420611/10000000000) (778570909/5000000000) (imul_nn (564629861/5000000000) (1130302707/10000000000) pt75.2 hd3.1 (by norm_num)) (imul_nx (-426839111/10000000000) (426839111/10000000000) pt75.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1996894473/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1975638039/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (702420611/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (778570909/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5024865473/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2166737549/5000000000) := imul_px (-5024865473/10000000000) (-2166737549/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (308145739/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (391829827/5000000000) := imul_nn (308145739/10000000000) (391829827/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (3385186691/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7959125853/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1174078881/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (348376809/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4r : (110210401708957161/4000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (88514894957561803/3200000000000000) := imul_nn (110210401708957161/4000000000000000) (88514894957561803/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2537403/1048576) (2651205/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (5067/2048) (56901/1048576) (by norm_num) hx4
  have hc4r : (-4094897253/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-469151721/625000000) := cos_encl2 _ (5067/2048) (isub (-4094897253/5000000000) (-469151721/625000000) (imul_py (-7853892847/10000000000) (-1568465839/2000000000) pt76.1 hd4.1 (by norm_num)) (imul_px (-335901659/10000000000) (335901659/10000000000) pt76.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1438679013/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6616213251/10000000000) := sin_encl2 _ (5067/2048) (iadd (1438679013/2500000000) (6616213251/10000000000) (imul_nn (6180907723/10000000000) (309501079/500000000) pt76.2 hd4.1 (by norm_num)) (imul_nx (-426191671/10000000000) (426191671/10000000000) pt76.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4094897253/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-469151721/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1438679013/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (6616213251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-860846423/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1326960871/5000000000) := imul_px (-860846423/2500000000) (-1326960871/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2034598479/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (278177603/1000000000) := imul_nn (2034598479/10000000000) (278177603/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (332698769/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5305204111/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1976248221/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (974931221/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5r : (255900628076873553/8000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (205525221417948223/6400000000000000) := imul_nn (255900628076873553/8000000000000000) (205525221417948223/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (74927/131072) (91473/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (325/512) (8273/131072) (by norm_num) hx5
  have hc5r : (3830892563/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (131662337/156250000) := cos_encl2 _ (325/512) (isub (3830892563/5000000000) (131662337/156250000) (imul_nn (803606769/1000000000) (2013026751/2500000000) pt77.1 hd5.1 (by norm_num)) (imul_px (-93570641/2500000000) (93570641/2500000000) pt77.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (338115211/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6438120831/10000000000) := sin_encl2 _ (325/512) (iadd (338115211/625000000) (6438120831/10000000000) (imul_nn (5918076113/10000000000) (2964944047/5000000000) pt77.2 hd5.1 (by norm_num)) (imul_px (-508232737/10000000000) (508232737/10000000000) pt77.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (3830892563/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (131662337/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (338115211/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (6438120831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (458281377/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (770416331/2500000000) := imul_nn (458281377/2000000000) (770416331/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (404479901/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2354523673/10000000000) := imul_nn (404479901/2500000000) (2354523673/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (224735783/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1677373887/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1190364061/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (12103835883/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp43 rp44 h1 h2
  have hx6r : (284889755607112239/8000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (457615368441072553/12800000000000000) := imul_nn (284889755607112239/8000000000000000) (457615368441072553/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (274923/65536) (284117/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (8735/2048) (4597/65536) (by norm_num) hx6
  have hc6r : (-1239337121/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3681805723/10000000000) := cos_encl2 _ (8735/2048) (isub (-1239337121/2500000000) (-3681805723/10000000000) (imul_py (-2162448511/5000000000) (-862851437/2000000000) pt78.1 hd6.1 (by norm_num)) (imul_nx (-316225731/5000000000) (316225731/5000000000) pt78.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1863951427/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8690838783/10000000000) := sin_encl2 _ (8735/2048) (iadd (-1863951427/2000000000) (-8690838783/10000000000) (imul_py (-2254097183/2500000000) (-4497103593/5000000000) pt78.2 hd6.1 (by norm_num)) (imul_nx (-303368403/10000000000) (303368403/10000000000) pt78.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1239337121/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3681805723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1863951427/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8690838783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-808863269/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-960388973/10000000000) := imul_px (-808863269/5000000000) (-960388973/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-38016337/125000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1133490787/5000000000) := imul_px (-38016337/125000000) (-1133490787/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (4000668037/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3713240231/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (810200691/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (9836854309/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7r : (309399713699646261/8000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (621231815086193127/16000000000000000) := imul_nn (309399713699646261/8000000000000000) (621231815086193127/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1023023/1048576) (1182673/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1077/1024) (79825/1048576) (by norm_num) hx7
  have hc7r : (1071268211/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2810731837/5000000000) := cos_encl2 _ (1077/1024) (isub (1071268211/2500000000) (2810731837/5000000000) (imul_nn (309130087/625000000) (2480227563/5000000000) pt79.1 hd7.1 (by norm_num)) (imul_px (-165252137/2500000000) (165252137/2500000000) pt79.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1035022509/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2265147511/2500000000) := sin_encl2 _ (1077/1024) (iadd (1035022509/1250000000) (2265147511/2500000000) (imul_nn (8657804899/10000000000) (8682965217/10000000000) pt79.2 hd7.1 (by norm_num)) (imul_px (-377624827/10000000000) (377624827/10000000000) pt79.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1071268211/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2810731837/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1035022509/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2265147511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (497856759/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (333191057/2000000000) := imul_nn (497856759/5000000000) (333191057/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (962024163/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1342580753/5000000000) := imul_nn (962024163/5000000000) (1342580753/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (999276311/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9092435747/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4202826927/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2504403163/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp49 rp50 h1 h2
  have hx8r : (330631205126945259/8000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2655446848726288379/64000000000000000) := imul_nn (330631205126945259/8000000000000000) (2655446848726288379/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (1902967/524288) (1988233/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (475/128) (42633/524288) (by norm_num) hx8
  have hc8r : (-4430450959/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1591267731/2000000000) := cos_encl2 _ (475/128) (isub (-4430450959/5000000000) (-1591267731/2000000000) (imul_py (-2105635841/2500000000) (-8394697209/10000000000) pt80.1 hd8.1 (by norm_num)) (imul_nx (-219179277/5000000000) (219179277/5000000000) pt80.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3037845537/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1172023329/2500000000) := sin_encl2 _ (475/128) (iadd (-3037845537/5000000000) (-1172023329/2500000000) (imul_py (-2695401793/5000000000) (-1343245201/2500000000) pt80.2 hd8.1 (by norm_num)) (imul_nx (-10701367/156250000) (10701367/156250000) pt80.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4430450959/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1591267731/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3037845537/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1172023329/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2415721601/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1306729/7812500) := imul_px (-2415721601/10000000000) (-1306729/7812500) hp8 hc8 (by norm_num)
  have hi8 : (-1656397769/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-985549601/10000000000) := imul_px (-1656397769/10000000000) (-985549601/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1290329977/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7419822627/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1349851217/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5768233107/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1391216743/5000000000) (-161291247/2500000000) hM hS8 (by norm_num)
  have e2 := imul_nn (134141464689/10000000000) (230188552427/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-2415721601/1250000000) (-2613458/1953125) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (22406651679/2000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (216162482479/10000000000) := iadd (22406651679/2000000000) (216162482479/10000000000) (iadd (131359031203/10000000000) (229543387439/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10258123317/2000000000) (29609729671/2000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-4326174831/10000000000) (-1687314021/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (-1656397769/1250000000) (-985549601/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (30431163707/5000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (82813002669/5000000000) := isub (30431163707/5000000000) (82813002669/5000000000) (isub (26488965303/5000000000) (76187411593/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1306729/31250000) (905895601/10000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-6610062347/2000000000) (-19587798319/10000000000) hT hi8 (by norm_num)
  have hY := iadd (-6526431691/2000000000) (-9340951359/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4820119507/1000000000) (-207769911/62500000) hT hr8 (by norm_num)
  have v2 := imul_nx (1231937/50000000) (155287291/2500000000) hM hi8 (by norm_num)
  have hYI := isub (-24411172117/5000000000) (-837239329/250000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-3984084472657/10000000000) (-25291/64) hm hsq (by norm_num)
  have hwi := imul_nn (159/32) (1277/128) hT h2s (by norm_num)
  have g1 := imul_nx (33048483139/500000000) (962443892081/10000000000) hw hr8 (by norm_num)
  have g2 := imul_px (-4131288967/2500000000) (-4896949579/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (20138890841/312500000) (478773471251/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4820119507/2000000000) (-207769911/250000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (97365370933/2500000000) (329961431601/5000000000) hw hi8 (by norm_num)
  have hZI := isub (-684023460737/10000000000) (-99443070043/2500000000) g3 g4 (by norm_num)
  have hPR2 : (128087173367/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (9698120361/400000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (70481869611/10000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (46473429051/2500000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (128087173367/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (70481869611/10000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (5/8) (3/4) (1277/64) (4573923/16777216) (128087173367/10000000000) (70481869611/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

end RB2_GX_c2
end EM

#print axioms EM.RB2_GX_c2.tile0
#print axioms EM.RB2_GX_c2.tile1
#print axioms EM.RB2_GX_c2.tile2
#print axioms EM.RB2_GX_c2.tile3
#print axioms EM.RB2_GX_c2.tile4
#print axioms EM.RB2_GX_c2.tile5
#print axioms EM.RB2_GX_c2.tile6
#print axioms EM.RB2_GX_c2.tile7
