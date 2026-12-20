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
namespace RB2_GX_c3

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

theorem pt0 : ((2761448841/10000000000) ≤ Real.cos (661/512) ∧ Real.cos (661/512) ≤ (1380724421/5000000000)) ∧ ((4805580097/5000000000) ≤ Real.sin (661/512) ∧ Real.sin (661/512) ≤ (1922232039/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 6 8 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 5 8 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1999252853/2000000000) ≤ Real.cos (3189/1024) ∧ Real.cos (3189/1024) ≤ (-1249533033/1250000000)) ∧ ((273314371/10000000000) ≤ Real.sin (3189/1024) ∧ Real.sin (3189/1024) ≤ (68328593/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 6 8 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 5 8 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-8477470917/10000000000) ≤ Real.cos (5289/2048) ∧ Real.cos (5289/2048) ≤ (-2119367729/2500000000)) ∧ ((132600167/250000000) ≤ Real.sin (5289/2048) ∧ Real.sin (5289/2048) ≤ (5304006681/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 6 8 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 5 8 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((7246610659/10000000000) ≤ Real.cos (1557/2048) ∧ Real.cos (1557/2048) ≤ (362330533/500000000)) ∧ ((861381829/1250000000) ≤ Real.sin (1557/2048) ∧ Real.sin (1557/2048) ≤ (6891054633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 6 8 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 5 8 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-3023104059/10000000000) ≤ Real.cos (4511/1024) ∧ Real.cos (4511/1024) ≤ (-1511552029/5000000000)) ∧ ((-1906419071/2000000000) ≤ Real.sin (4511/1024) ∧ Real.sin (4511/1024) ≤ (-4766047677/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 6 8 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 5 8 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((1792659503/5000000000) ≤ Real.cos (1233/1024) ∧ Real.cos (1233/1024) ≤ (3585319007/10000000000)) ∧ ((37340699/40000000) ≤ Real.sin (1233/1024) ∧ Real.sin (1233/1024) ≤ (9335174751/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 6 8 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 5 8 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7438776013/10000000000) ≤ Real.cos (7933/2048) ∧ Real.cos (7933/2048) ≤ (-1859694003/2500000000)) ∧ ((-835394849/1250000000) ≤ Real.sin (7933/2048) ∧ Real.sin (7933/2048) ≤ (-6683158791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 6 8 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 5 8 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((9984791851/10000000000) ≤ Real.cos (12755/2048) ∧ Real.cos (12755/2048) ≤ (2496197963/2500000000)) ∧ ((-55129999/1000000000) ≤ Real.sin (12755/2048) ∧ Real.sin (12755/2048) ≤ (-551299989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 6 8 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 5 8 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1118365753/5000000000) ≤ Real.cos (2755/2048) ∧ Real.cos (2755/2048) ≤ (2236731507/10000000000)) ∧ ((9746642097/10000000000) ≤ Real.sin (2755/2048) ∧ Real.sin (2755/2048) ≤ (4873321049/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 9 16 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 8 16 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2495779587/2500000000) ≤ Real.cos (6553/2048) ∧ Real.cos (6553/2048) ≤ (-9983118347/10000000000)) ∧ ((-290408359/5000000000) ≤ Real.sin (6553/2048) ∧ Real.sin (6553/2048) ≤ (-580816717/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 9 16 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 8 16 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4499703217/5000000000) ≤ Real.cos (2755/1024) ∧ Real.cos (2755/1024) ≤ (-8999406433/10000000000)) ∧ ((4360124291/10000000000) ≤ Real.sin (2755/1024) ∧ Real.sin (2755/1024) ≤ (1090031073/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 9 16 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 8 16 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((6323367441/10000000000) ≤ Real.cos (1815/2048) ∧ Real.cos (1815/2048) ≤ (3161683721/5000000000)) ∧ ((193673411/250000000) ≤ Real.sin (1815/2048) ∧ Real.sin (1815/2048) ≤ (7746936441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 9 16 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 8 16 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-831019783/5000000000) ≤ Real.cos (9309/2048) ∧ Real.cos (9309/2048) ≤ (-332407913/2000000000)) ∧ ((-9860913979/10000000000) ≤ Real.sin (9309/2048) ∧ Real.sin (9309/2048) ≤ (-4930456989/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 9 16 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 8 16 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((213190421/1000000000) ≤ Real.cos (2777/2048) ∧ Real.cos (2777/2048) ≤ (2131904211/10000000000)) ∧ ((4885053337/5000000000) ≤ Real.sin (2777/2048) ∧ Real.sin (2777/2048) ≤ (390804267/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 9 16 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 8 16 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-250351009/400000000) ≤ Real.cos (4133/1024) ∧ Real.cos (4133/1024) ≤ (-782346903/1250000000)) ∧ ((-1559842719/2000000000) ≤ Real.sin (4133/1024) ∧ Real.sin (4133/1024) ≤ (-3899606797/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 9 16 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 8 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((1986396741/2000000000) ≤ Real.cos (239/2048) ∧ Real.cos (239/2048) ≤ (4965991853/5000000000)) ∧ ((1164345169/10000000000) ≤ Real.sin (239/2048) ∧ Real.sin (239/2048) ≤ (116434517/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 9 16 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 8 16 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-1227258833/2000000000) ≤ Real.cos (2285/1024) ∧ Real.cos (2285/1024) ≤ (-1534073541/2500000000)) ∧ ((789594161/1000000000) ≤ Real.sin (2285/1024) ∧ Real.sin (2285/1024) ≤ (7895941611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 9 16 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 8 16 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-5382388169/10000000000) ≤ Real.cos (8487/2048) ∧ Real.cos (8487/2048) ≤ (-672798521/1250000000)) ∧ ((-2106980921/2500000000) ≤ Real.sin (8487/2048) ∧ Real.sin (8487/2048) ≤ (-8427923683/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 9 16 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 8 16 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 10 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 9 16 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 10 16 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 9 16 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt70 : ((213180657/1250000000) ≤ Real.cos (1433/1024) ∧ Real.cos (1433/1024) ≤ (1705445257/10000000000)) ∧ ((9853499707/10000000000) ≤ Real.sin (1433/1024) ∧ Real.sin (1433/1024) ≤ (2463374927/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-9896424577/10000000000) ≤ Real.cos (6729/2048) ∧ Real.cos (6729/2048) ≤ (-77315817/78125000)) ∧ ((-1435541923/10000000000) ≤ Real.sin (6729/2048) ∧ Real.sin (6729/2048) ≤ (-717770961/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-294321603/312500000) ≤ Real.cos (1433/512) ∧ Real.cos (1433/512) ≤ (-1883658259/2000000000)) ∧ ((1680460433/5000000000) ≤ Real.sin (1433/512) ∧ Real.sin (1433/512) ≤ (3360920867/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((2652022221/5000000000) ≤ Real.cos (259/256) ∧ Real.cos (259/256) ≤ (5304044443/10000000000)) ∧ ((8477447289/10000000000) ≤ Real.sin (259/256) ∧ Real.sin (259/256) ≤ (847744729/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-68317461/2500000000) ≤ Real.cos (9595/2048) ∧ Real.cos (9595/2048) ≤ (-273269843/10000000000)) ∧ ((-9996265483/10000000000) ≤ Real.sin (9595/2048) ∧ Real.sin (9595/2048) ≤ (-4998132741/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((314710963/5000000000) ≤ Real.cos (193/128) ∧ Real.cos (193/128) ≤ (629421927/10000000000)) ∧ ((9980171743/10000000000) ≤ Real.sin (193/128) ∧ Real.sin (193/128) ≤ (311880367/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-49179213/100000000) ≤ Real.cos (4299/1024) ∧ Real.cos (4299/1024) ≤ (-4917921299/10000000000)) ∧ ((-4353563199/5000000000) ≤ Real.sin (4299/1024) ∧ Real.sin (4299/1024) ≤ (-8707126397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((9586506067/10000000000) ≤ Real.cos (591/2048) ∧ Real.cos (591/2048) ≤ (2396626517/2500000000)) ∧ ((2845856887/10000000000) ≤ Real.sin (591/2048) ∧ Real.sin (591/2048) ≤ (355732111/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-931084587/1250000000) ≤ Real.cos (2469/1024) ∧ Real.cos (2469/1024) ≤ (-1489735339/2000000000)) ∧ ((3336061131/5000000000) ≤ Real.sin (2469/1024) ∧ Real.sin (2469/1024) ≤ (6672122263/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-3717059977/10000000000) ≤ Real.cos (8871/2048) ∧ Real.cos (8871/2048) ≤ (-464632497/1250000000)) ∧ ((-9283505003/10000000000) ≤ Real.sin (8871/2048) ∧ Real.sin (8871/2048) ≤ (-4641752501/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((1225401903/1250000000) ≤ Real.cos (12461/2048) ∧ Real.cos (12461/2048) ≤ (392128609/400000000)) ∧ ((-493518697/2500000000) ≤ Real.sin (12461/2048) ∧ Real.sin (12461/2048) ≤ (-1974074787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 9 16 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 8 16 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 10 16 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 9 16 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 6 8 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 5 8 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 11 (by norm_num) (3/4) 6 8 (1388817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 5 8 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((188658393/625000000) ≤ Real.cos (2589/2048) ∧ Real.cos (2589/2048) ≤ (3018534289/10000000000)) ∧ ((9533543451/10000000000) ≤ Real.sin (2589/2048) ∧ Real.sin (2589/2048) ≤ (2383385863/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 7 8 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 6 8 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((-9975297203/10000000000) ≤ Real.cos (3145/1024) ∧ Real.cos (3145/1024) ≤ (-4987648601/5000000000)) ∧ ((702456917/10000000000) ≤ Real.sin (3145/1024) ∧ Real.sin (3145/1024) ≤ (351228459/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 7 8 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 6 8 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((-163553803/200000000) ≤ Real.cos (2589/1024) ∧ Real.cos (2589/1024) ≤ (-8177690149/10000000000)) ∧ ((143886639/250000000) ≤ Real.sin (2589/1024) ∧ Real.sin (2589/1024) ≤ (5755465561/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 7 8 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 6 8 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((1533201717/2000000000) ≤ Real.cos (357/512) ∧ Real.cos (357/512) ≤ (3833004293/5000000000)) ∧ ((6421239161/10000000000) ≤ Real.sin (357/512) ∧ Real.sin (357/512) ≤ (3210619581/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 7 8 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 6 8 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((-3680768019/10000000000) ≤ Real.cos (8879/2048) ∧ Real.cos (8879/2048) ≤ (-1840384009/5000000000)) ∧ ((-581122119/625000000) ≤ Real.sin (8879/2048) ∧ Real.sin (8879/2048) ≤ (-9297953903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 7 8 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 6 8 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((107132827/250000000) ≤ Real.cos (1155/1024) ∧ Real.cos (1155/1024) ≤ (4285313081/10000000000)) ∧ ((4517634663/5000000000) ≤ Real.sin (1155/1024) ∧ Real.sin (1155/1024) ≤ (9035269327/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 7 8 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 6 8 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1277/64) ≤ t) (h4 : t ≤ (641/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1277/64) ≤ t ∧ t ≤ (641/32) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (442574474786930439/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (222153671369747297/16000000000000000) := imul_nn (442574474786930439/32000000000000000) (222153671369747297/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (10353/8192) (10799/8192) hx2r (by norm_num)
  have hd2 := dtrig _ (661/512) (223/8192) (by norm_num) hx2
  have hc2r : (2498793771/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3023080767/10000000000) := cos_encl2 _ (661/512) (isub (2498793771/10000000000) (3023080767/10000000000) (imul_nn (86263303/312500000) (1380724421/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-10465277/400000000) (10465277/400000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9532427887/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9686331471/10000000000) := sin_encl2 _ (661/512) (iadd (9532427887/10000000000) (9686331471/10000000000) (imul_nn (9607599163/10000000000) (1922232039/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-18792819/2500000000) (18792819/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (2498793771/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3023080767/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9532427887/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9686331471/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (37144783/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1960225779/10000000000) := imul_nn (37144783/250000000) (1960225779/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1133602843/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1256162049/2000000000) := imul_nn (1133602843/2000000000) (1256162049/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (287144783/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (11960225779/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1133602843/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1256162049/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (701463946313993153/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (704210477036828359/32000000000000000) := imul_nn (701463946313993153/32000000000000000) (704210477036828359/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (402547/131072) (413837/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (3189/1024) (5645/131072) (by norm_num) hx3
  have hc3r : (-200160707/200000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9975222409/10000000000) := cos_encl2 _ (3189/1024) (isub (-200160707/200000000) (-9975222409/10000000000) (imul_py (-1999252853/2000000000) (-4993496747/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-2354217/2000000000) (2354217/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-157457539/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (703832803/10000000000) := sin_encl2 _ (3189/1024) (iadd (-157457539/10000000000) (703832803/10000000000) (imul_nn (68265223/2500000000) (68328593/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-430518431/10000000000) (430518431/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-200160707/200000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9975222409/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-157457539/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (703832803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-503672397/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4376042277/10000000000) := imul_px (-503672397/1000000000) (-4376042277/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-39621671/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (35421653/1000000000) := imul_px (-39621671/5000000000) (35421653/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (128981347/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3792091751/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5588770873/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (265401071/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (885148949574454683/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (44430734273920999/1600000000000000) := imul_nn (885148949574454683/32000000000000000) (44430734273920999/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (331371/131072) (345621/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (5289/2048) (7125/131072) (by norm_num) hx4
  have hc4r : (-8765793729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8176622859/10000000000) := cos_encl2 _ (5289/2048) (isub (-8765793729/10000000000) (-8176622859/10000000000) (imul_py (-8477470917/10000000000) (-8464945671/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-72080703/2500000000) (72080703/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (604417451/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (288241861/500000000) := sin_encl2 _ (5289/2048) (iadd (604417451/1250000000) (288241861/500000000) (imul_nn (5296170147/10000000000) (5304006681/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-460830539/10000000000) (460830539/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-8765793729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8176622859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (604417451/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (288241861/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-3685563623/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-2890871467/10000000000) := imul_px (-3685563623/10000000000) (-2890871467/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1709549963/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (605954093/2500000000) := imul_nn (1709549963/10000000000) (605954093/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2763503727/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (938662407/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1824580209/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (9058843147/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (2055252214177154259/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (103164970187082859/3200000000000000) := imul_nn (2055252214177154259/64000000000000000) (103164970187082859/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (365625/524288) (431559/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1557/2048) (32967/524288) (by norm_num) hx5
  have hc5r : (6798978191/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (191997929/250000000) := cos_encl2 _ (1557/2048) (isub (6798978191/10000000000) (191997929/250000000) (imul_nn (7232284691/10000000000) (362330533/500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-866613/20000000) (866613/20000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (3210883931/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7346718341/10000000000) := sin_encl2 _ (1557/2048) (iadd (3210883931/5000000000) (7346718341/10000000000) (imul_nn (687743157/1000000000) (6891054633/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-113915927/2500000000) (113915927/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (6798978191/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (191997929/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (3210883931/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (7346718341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (81334703/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (561733687/2000000000) := imul_nn (81334703/400000000) (561733687/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (1920555439/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1343406151/5000000000) := imul_nn (1920555439/10000000000) (1343406151/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (2398435651/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (750198047/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (368755051/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (11745655449/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (2288076842203033517/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (229703563955150749/6400000000000000) := imul_nn (2288076842203033517/64000000000000000) (229703563955150749/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (1136465/262144) (1173167/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (4511/1024) (18351/262144) (by norm_num) hx6
  have hc6r : (-3690384187/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174208291/5000000000) := cos_encl2 _ (4511/1024) (isub (-3690384187/10000000000) (-1174208291/5000000000) (imul_py (-3023104059/10000000000) (-301569671/1000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2606563/39062500) (2606563/39062500) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9743723249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2324277871/2500000000) := sin_encl2 _ (4511/1024) (iadd (-9743723249/10000000000) (-2324277871/2500000000) (imul_py (-1906419071/2000000000) (-4754369689/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-105813947/5000000000) (105813947/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-3690384187/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1174208291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9743723249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2324277871/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-240855871/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-122515611/2000000000) := imul_px (-240855871/2000000000) (-122515611/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-635931879/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1212563077/5000000000) := imul_px (-635931879/2000000000) (-1212563077/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (3592591947/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1377880483/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (75490211/125000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1864105859/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (2484927260342441983/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (311832101386256691/8000000000000000) := imul_nn (2484927260342441983/64000000000000000) (311832101386256691/8000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1182659/1048576) (1342525/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1233/1024) (79933/1048576) (by norm_num) hx7
  have hc7r : (572656199/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4296939837/10000000000) := cos_encl2 _ (1233/1024) (isub (572656199/2000000000) (4296939837/10000000000) (imul_nn (142996073/400000000) (3585319007/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-71162083/1000000000) (71162083/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9034742259/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2402120949/2500000000) := sin_encl2 _ (1233/1024) (iadd (9034742259/10000000000) (2402120949/2500000000) (imul_nn (1163506413/1250000000) (9335174751/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-54661809/2000000000) (54661809/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (572656199/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (4296939837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9034742259/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2402120949/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (133066937/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1273424511/10000000000) := imul_nn (133066937/2000000000) (1273424511/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1049692191/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (569506637/2000000000) := imul_nn (1049692191/5000000000) (569506637/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (532240829/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4081413463/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4069300631/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (152100781/125000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (2655446848723956577/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1332922028217346007/32000000000000000) := imul_nn (2655446848723956577/64000000000000000) (1332922028217346007/32000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (994113/262144) (1036735/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7933/2048) (21311/262144) (by norm_num) hx8
  have hc8r : (-7982083497/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6870887541/10000000000) := cos_encl2 _ (7933/2048) (isub (-7982083497/10000000000) (-6870887541/10000000000) (imul_py (-7438776013/10000000000) (-296567801/400000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-135826871/2500000000) (135826871/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1821973547/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60563393/100000000) := sin_encl2 _ (7933/2048) (iadd (-1821973547/2500000000) (-60563393/100000000) (imul_py (-835394849/1250000000) (-832634337/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-151183849/2500000000) (151183849/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7982083497/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6870887541/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1821973547/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-60563393/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1088065961/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-57777011/400000000) := imul_px (-1088065961/5000000000) (-57777011/400000000) hp8 hc8 (by norm_num)
  have hi8 : (-397375427/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-318296927/2500000000) := imul_px (-397375427/2000000000) (-318296927/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (208179471/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6718401651/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6151724127/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2723718693/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (701463946314289417/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1408420954073088151/32000000000000000) := imul_nn (701463946314289417/16000000000000000) (1408420954073088151/32000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 6 (6440357/1048576) (6620763/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (12755/2048) (90203/1048576) (by norm_num) hx9
  have hc9r : (9900422047/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (125402713/125000000) := cos_encl2 _ (12755/2048) (isub (9900422047/10000000000) (125402713/125000000) (imul_nn (1989569447/2000000000) (2496197963/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-11856297/2500000000) (11856297/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-352558641/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (77418611/2500000000) := sin_encl2 _ (12755/2048) (iadd (-352558641/2500000000) (77418611/2500000000) (imul_py (-55129999/1000000000) (-54926013/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-429467287/5000000000) (429467287/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (9900422047/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (125402713/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-352558641/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (77418611/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1905335503/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (508189443/2000000000) := imul_nn (1905335503/10000000000) (508189443/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-357182423/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (78433951/10000000000) := imul_px (-357182423/10000000000) (78433951/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (3987130213/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4629674433/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (724317713/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (10973308723/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-138890233/400000000) (-996782553/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (115619214937/10000000000) (109904545179/5000000000) hT hI9 (by norm_num)
  have e3 := icmul (17148019527/10000000000) (4573704987/2000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (129294978639/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (12084041637/500000000) := iadd (129294978639/10000000000) (12084041637/500000000) (iadd (14018369889/1250000000) (43762461561/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (79555707531/10000000000) (185476331973/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-1028747693/2500000000) (-724317713/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (-3214641807/10000000000) (705905559/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (40149218699/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (24100745569/1250000000) := isub (40149218699/5000000000) (24100745569/1250000000) (isub (81004342957/10000000000) (37918264549/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-476427603/5000000000) (-3810671/80000000) hM hr9 (by norm_num)
  have u2 := imul_px (-7154810411/10000000000) (1571130081/10000000000) hT hi9 (by norm_num)
  have hY := iadd (-8107665617/10000000000) (547398103/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (19008698729/5000000000) (50898348901/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (-7353183/2500000000) (133943409/10000000000) hM hi9 (by norm_num)
  have hYI := isub (37883454049/10000000000) (50927761633/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-411169/1024) (-248927154541/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (1277/256) (641/64) hT h2s (by norm_num)
  have g1 := imul_py (-1020272192817/10000000000) (-189715898083/2500000000) hw hr9 (by norm_num)
  have g2 := imul_px (-1788702603/5000000000) (785565041/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-1023849598023/10000000000) (-758078027291/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2376087341/2500000000) (25449174451/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (-3936719873/1250000000) (143420253597/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-133915904233/10000000000) (11388586687/2000000000) g3 g4 (by norm_num)
  have hPR2 : (23853498333/2000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (59678856139/2500000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6699324313/1250000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (2724866983/156250000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (23853498333/2000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6699324313/1250000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (5/8) (3/4) (641/32) (132791/524288) (23853498333/2000000000) (6699324313/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (641/32) ≤ t) (h4 : t ≤ (1287/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (641/32) ≤ t ∧ t ≤ (1287/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (222153671369163987/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (446040210690896679/32000000000000000) := imul_nn (222153671369163987/16000000000000000) (446040210690896679/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (691033/524288) (719527/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2755/2048) (14247/524288) (by norm_num) hx2
  have hc2r : (1971050461/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2501586721/10000000000) := cos_encl2 _ (2755/2048) (isub (1971050461/10000000000) (2501586721/10000000000) (imul_nn (89436227/400000000) (2236731507/10000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-132427607/5000000000) (132427607/5000000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (605141411/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9807423031/10000000000) := sin_encl2 _ (2755/2048) (iadd (605141411/625000000) (9807423031/10000000000) (imul_nn (9743043509/10000000000) (4873321049/5000000000) pt24.2 hd2.1 (by norm_num)) (imul_px (-60780933/10000000000) (60780933/10000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (1971050461/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2501586721/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (605141411/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9807423031/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (1334652667/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (221111169/1250000000) := imul_nn (1334652667/10000000000) (221111169/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (6556127217/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (6934896967/10000000000) := imul_nn (6556127217/10000000000) (6934896967/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (11334652667/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1471111169/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (6556127217/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (6934896967/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (352105238517830549/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1413914015517001713/64000000000000000) := imul_nn (352105238517830549/16000000000000000) (1413914015517001713/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (827473/262144) (850095/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (6553/2048) (11311/262144) (by norm_num) hx3
  have hc3r : (-2502044863/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-994876419/1000000000) := cos_encl2 _ (6553/2048) (isub (-2502044863/2500000000) (-994876419/1000000000) (imul_py (-2495779587/2500000000) (-4986912647/5000000000) pt27.1 hd3.1 (by norm_num)) (imul_nx (-1566319/625000000) (1566319/625000000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-252892179/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990481/200000000) := sin_encl2 _ (6553/2048) (iadd (-252892179/2500000000) (-2990481/200000000) (imul_py (-290408359/5000000000) (-36267253/625000000) pt27.2 hd3.1 (by norm_num)) (imul_nx (-215375999/5000000000) (215375999/5000000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2502044863/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-994876419/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-252892179/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2990481/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5778226787/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1340689901/2500000000) := imul_px (-5778226787/10000000000) (-1340689901/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-584029641/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-80599109/10000000000) := imul_px (-584029641/10000000000) (-80599109/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (138910647/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1601532437/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (746512197/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3427148929/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (444307342738626039/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (89208042138122193/3200000000000000) := imul_nn (444307342738626039/16000000000000000) (89208042138122193/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (691033/262144) (719527/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (2755/1024) (14247/262144) (by norm_num) hx4
  have hc4r : (-4618185217/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-218728791/250000000) := cos_encl2 _ (2755/1024) (isub (-4618185217/5000000000) (-218728791/250000000) (imul_py (-4499703217/5000000000) (-224652891/250000000) pt30.1 hd4.1 (by norm_num)) (imul_px (-59241/2500000) (59241/2500000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3864585363/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4849223961/10000000000) := sin_encl2 _ (2755/1024) (iadd (3864585363/10000000000) (4849223961/10000000000) (imul_nn (544210629/1250000000) (1090031073/2500000000) pt30.2 hd4.1 (by norm_num)) (imul_nx (-489099669/10000000000) (489099669/10000000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4618185217/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-218728791/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3864585363/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4849223961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-4618186319/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-802300487/2000000000) := imul_px (-4618186319/10000000000) (-802300487/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (442979909/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2424612559/10000000000) := imul_nn (442979909/2500000000) (2424612559/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (938239561/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2394627313/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1936004303/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (9278910417/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (1031649701869660047/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (207134659330383213/6400000000000000) := imul_nn (1031649701869660047/32000000000000000) (207134659330383213/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (863107/1048576) (995453/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1815/2048) (66173/1048576) (by norm_num) hx5
  have hc5r : (5821886141/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6812257161/10000000000) := cos_encl2 _ (1815/2048) (isub (5821886141/10000000000) (6812257161/10000000000) (imul_nn (315538793/500000000) (3161683721/5000000000) pt33.1 hd5.1 (by norm_num)) (imul_px (-488889719/10000000000) (488889719/10000000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (3666229143/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8145988293/10000000000) := sin_encl2 _ (1815/2048) (iadd (3666229143/5000000000) (8145988293/10000000000) (imul_nn (3865755069/5000000000) (7746936441/10000000000) pt33.2 hd5.1 (by norm_num)) (imul_px (-99762963/2500000000) (99762963/2500000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (5821886141/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (6812257161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (3666229143/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (8145988293/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (29430857/125000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (3046535201/10000000000) := imul_nn (29430857/125000000) (3046535201/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (92667791/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3642998127/10000000000) := imul_nn (92667791/312500000) (3642998127/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3292708121/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2720581257/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2677346631/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (201904821/156250000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (1148517819774584561/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (461198887379530443/12800000000000000) := imul_nn (1148517819774584561/32000000000000000) (461198887379530443/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (4692641/1048576) (4839775/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (9309/2048) (73567/1048576) (by norm_num) hx6
  have hc6r : (-117693551/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-966117599/10000000000) := cos_encl2 _ (9309/2048) (isub (-117693551/500000000) (-966117599/10000000000) (imul_py (-831019783/5000000000) (-1657949053/10000000000) pt36.1 hd6.1 (by norm_num)) (imul_nx (-345915727/5000000000) (345915727/5000000000) pt36.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-623595059/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-388801517/400000000) := sin_encl2 _ (9309/2048) (iadd (-623595059/625000000) (-388801517/400000000) (imul_py (-9860913979/10000000000) (-983664489/1000000000) pt36.2 hd6.1 (by norm_num)) (imul_nx (-23321393/2000000000) (23321393/2000000000) pt36.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-117693551/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-966117599/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-623595059/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-388801517/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-120120517/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-352630399/10000000000) := imul_px (-120120517/1250000000) (-352630399/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-4073307207/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-3547788443/10000000000) := imul_px (-4073307207/10000000000) (-3547788443/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (466348797/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1017706423/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (6636079317/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (9374120101/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7r : (1247328405543856939/32000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (626096590458833637/16000000000000000) := imul_nn (1247328405543856939/32000000000000000) (626096590458833637/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (335517/262144) (375395/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (2777/2048) (19939/262144) (by norm_num) hx7
  have hc7r : (1382610827/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1437515363/5000000000) := cos_encl2 _ (2777/2048) (isub (1382610827/10000000000) (1437515363/5000000000) (imul_nn (1062868671/5000000000) (2131904211/10000000000) pt39.1 hd7.1 (by norm_num)) (imul_px (-148625303/2000000000) (148625303/2000000000) pt39.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9579689811/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2483065493/2500000000) := sin_encl2 _ (2777/2048) (iadd (9579689811/10000000000) (2483065493/2500000000) (imul_nn (2435461277/2500000000) (390804267/400000000) pt39.2 hd7.1 (by norm_num)) (imul_px (-162155297/10000000000) (162155297/10000000000) pt39.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1382610827/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1437515363/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9579689811/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2483065493/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (18509391/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (271664971/2500000000) := imul_nn (18509391/400000000) (271664971/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1603074243/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3754043581/10000000000) := imul_nn (1603074243/5000000000) (3754043581/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (69861969/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6175191999/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (9842227803/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6564081841/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp43 rp44 h1 h2
  have hx8r : (1332922028216175541/32000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2676241264143095649/64000000000000000) := imul_nn (1332922028216175541/32000000000000000) (2676241264143095649/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (259175/65536) (269849/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (4133/1024) (5337/65536) (by norm_num) hx8
  have hc8r : (-689391321/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-175090113/312500000) := cos_encl2 _ (4133/1024) (isub (-689391321/1000000000) (-175090113/312500000) (imul_py (-250351009/400000000) (-6238021601/10000000000) pt42.1 hd8.1 (by norm_num)) (imul_nx (-127027597/2000000000) (127027597/2000000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-8308904199/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7263661391/10000000000) := sin_encl2 _ (4133/1024) (iadd (-8308904199/10000000000) (-7263661391/10000000000) (imul_py (-1559842719/2000000000) (-1554670399/2000000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-127422651/2500000000) (127422651/2500000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-689391321/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-175090113/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-8308904199/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7263661391/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-152335461/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-869747733/5000000000) := imul_px (-152335461/625000000) (-869747733/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-73441061/250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2255107713/10000000000) := imul_px (-73441061/250000000) (-2255107713/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (44638923/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4435696533/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6904585363/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (10873055969/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp46 rp47 h1 h2
  have hx9r : (352105238517979261/8000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2827828031032861857/64000000000000000) := imul_nn (352105238517979261/8000000000000000) (2827828031032861857/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (32351/1048576) (212385/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (239/2048) (90017/1048576) (by norm_num) hx9
  have hc9r : (9795430457/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10031939131/10000000000) := cos_encl2 _ (239/2048) (isub (9795430457/10000000000) (10031939131/10000000000) (imul_nn (4947692941/5000000000) (4965991853/5000000000) pt45.1 hd9.1 (by norm_num)) (imul_px (-3998217/400000000) (3998217/400000000) pt45.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (61484943/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (252121899/1250000000) := sin_encl2 _ (239/2048) (iadd (61484943/2000000000) (252121899/1250000000) (imul_nn (1160054737/10000000000) (116434517/1000000000) pt45.2 hd9.1 (by norm_num)) (imul_px (-426315011/5000000000) (426315011/5000000000) pt45.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (9795430457/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (10031939131/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (61484943/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (252121899/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (284617669/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (668796261/2000000000) := imul_nn (284617669/1000000000) (668796261/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (1116573/125000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (134465077/2000000000) := imul_nn (1116573/125000000) (134465077/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (1601644037/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3889838919/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6993911203/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (5772690677/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp49 rp50 h1 h2
  have hx10r : (147595704460858351/3200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1481713507342242603/32000000000000000) := imul_nn (147595704460858351/3200000000000000) (1481713507342242603/32000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (1122687/524288) (1217153/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (2285/1024) (47233/524288) (by norm_num) hx10
  have hc10r : (-136952759/200000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-540004877/1000000000) := cos_encl2 _ (2285/1024) (isub (-136952759/200000000) (-540004877/1000000000) (imul_py (-1227258833/2000000000) (-1222278511/2000000000) pt48.1 hd10.1 (by norm_num)) (imul_px (-142268757/2000000000) (142268757/2000000000) pt48.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7311081699/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8448759113/10000000000) := sin_encl2 _ (2285/1024) (iadd (7311081699/10000000000) (8448759113/10000000000) (imul_nn (7863899201/10000000000) (7895941611/10000000000) pt48.2 hd10.1 (by norm_num)) (imul_nx (-276408751/5000000000) (276408751/5000000000) pt48.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-136952759/200000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-540004877/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7311081699/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (8448759113/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1082707129/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-739379533/5000000000) := imul_px (-1082707129/5000000000) (-739379533/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (25025997/125000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2671733461/10000000000) := imul_nn (25025997/125000000) (2671733461/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (129734227/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1575229693/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (8995990963/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2843422963/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp52 rp53 h1 h2
  have hx11r : (768525434931577597/16000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (3086091216092651481/64000000000000000) := imul_nn (768525434931577597/16000000000000000) (3086091216092651481/64000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (4246941/1048576) (4443747/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (8487/2048) (98403/1048576) (by norm_num) hx11
  have hc11r : (-6173301727/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4567773871/10000000000) := cos_encl2 _ (8487/2048) (isub (-6173301727/10000000000) (-4567773871/10000000000) (imul_py (-5382388169/10000000000) (-5358687429/10000000000) pt51.1 hd11.1 (by norm_num)) (imul_nx (-395456779/5000000000) (395456779/5000000000) pt51.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-8933030747/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-788570521/1000000000) := sin_encl2 _ (8487/2048) (iadd (-8933030747/10000000000) (-788570521/1000000000) (imul_py (-2106980921/2500000000) (-8390812273/10000000000) pt51.2 hd11.1 (by norm_num)) (imul_nx (-505107063/10000000000) (505107063/10000000000) pt51.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-6173301727/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4567773871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-8933030747/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-788570521/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1861321257/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1185553071/10000000000) := imul_px (-1861321257/10000000000) (-1185553071/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-2693411201/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-511678243/2500000000) := imul_px (-2693411201/10000000000) (-511678243/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (-823447441/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5115365701/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3151289881/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (12170401843/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_nx (-2557682851/10000000000) (411723721/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (126248550857/10000000000) (122369587281/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (-20474533827/10000000000) (-13041083781/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (103216334179/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (116054907251/5000000000) := iadd (103216334179/10000000000) (116054907251/5000000000) (iadd (61845434003/5000000000) (245150898283/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2069876673/1250000000) (12858350893/1250000000) hT hS11 (by norm_num)
  have f2 := imul_py (-3042600461/5000000000) (-551475729/2000000000) hM hI11 (by norm_num)
  have f3 := icmul (-29627523211/10000000000) (-5628460673/2500000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (8712207953/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (138579531277/10000000000) := isub (8712207953/10000000000) (138579531277/10000000000) (isub (-13801634739/10000000000) (54476004033/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (129669867/2500000000) (930660629/10000000000) hM hr11 (by norm_num)
  have u2 := imul_px (-54162815871/10000000000) (-2049910961/500000000) hT hi11 (by norm_num)
  have hY := iadd (-53644136403/10000000000) (-40067558591/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-37430007153/10000000000) (-23748109953/10000000000) hT hr11 (by norm_num)
  have v2 := imul_nx (35817477/400000000) (1346705601/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-19388356377/5000000000) (-12321773439/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4046682128907/10000000000) (-411105/1024) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1287/512) hT h2s (by norm_num)
  have g1 := imul_nx (475963667239/10000000000) (376608773343/5000000000) hw hr11 (by norm_num)
  have g2 := imul_px (-423146999/625000000) (0) hwi hi11 (by norm_num)
  have hZ := iadd (93838663051/2000000000) (376608773343/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-935750179/2000000000) (0) hwi hr11 (by norm_num)
  have g4 := imul_nx (41084664861/500000000) (1089937897289/10000000000) hw hi11 (by norm_num)
  have hZI := isub (-136827081023/1250000000) (-41084664861/500000000) g3 g4 (by norm_num)
  have hPR2 : (63402304143/5000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (3307975953/125000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6370715513/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (151742938433/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (63402304143/5000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6370715513/5000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (1/2) (9/16) (1287/64) (5058523/16777216) (63402304143/5000000000) (6370715513/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (641/32) ≤ t) (h4 : t ≤ (1287/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (641/32) ≤ t ∧ t ≤ (1287/64) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp54 rp55 h1 h2
  have hx2r : (222153671369163987/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (446040210690896679/32000000000000000) := imul_nn (222153671369163987/16000000000000000) (446040210690896679/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (691033/524288) (719527/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2755/2048) (14247/524288) (by norm_num) hx2
  have hc2r : (1971050461/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2501586721/10000000000) := cos_encl2 _ (2755/2048) (isub (1971050461/10000000000) (2501586721/10000000000) (imul_nn (89436227/400000000) (2236731507/10000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-132427607/5000000000) (132427607/5000000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (605141411/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9807423031/10000000000) := sin_encl2 _ (2755/2048) (iadd (605141411/625000000) (9807423031/10000000000) (imul_nn (9743043509/10000000000) (4873321049/5000000000) pt24.2 hd2.1 (by norm_num)) (imul_px (-60780933/10000000000) (60780933/10000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (1971050461/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2501586721/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (605141411/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9807423031/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (319516947/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (846947079/5000000000) := imul_nn (319516947/2500000000) (846947079/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (3139084503/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (332043987/500000000) := imul_nn (3139084503/5000000000) (332043987/500000000) hp2 hs2 (by norm_num)
  have hS2 : (2819516947/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5846947079/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3139084503/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (332043987/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp56 rp57 h1 h2
  have hx3r : (352105238517830549/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1413914015517001713/64000000000000000) := imul_nn (352105238517830549/16000000000000000) (1413914015517001713/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (827473/262144) (850095/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (6553/2048) (11311/262144) (by norm_num) hx3
  have hc3r : (-2502044863/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-994876419/1000000000) := cos_encl2 _ (6553/2048) (isub (-2502044863/2500000000) (-994876419/1000000000) (imul_py (-2495779587/2500000000) (-4986912647/5000000000) pt27.1 hd3.1 (by norm_num)) (imul_nx (-1566319/625000000) (1566319/625000000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-252892179/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990481/200000000) := sin_encl2 _ (6553/2048) (iadd (-252892179/2500000000) (-2990481/200000000) (imul_py (-290408359/5000000000) (-36267253/625000000) pt27.2 hd3.1 (by norm_num)) (imul_nx (-215375999/5000000000) (215375999/5000000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2502044863/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-994876419/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-252892179/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2990481/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5394789657/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-200275669/400000000) := imul_px (-5394789657/10000000000) (-200275669/400000000) hp3 hc3 (by norm_num)
  have hi3 : (-545274041/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-120401/16000000) := imul_px (-545274041/10000000000) (-120401/16000000) hp3 hs3 (by norm_num)
  have hS3 : (5883278131/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6687002433/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1146578993/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1313125823/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp58 rp59 h1 h2
  have hx4r : (444307342738626039/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (89208042138122193/3200000000000000) := imul_nn (444307342738626039/16000000000000000) (89208042138122193/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (691033/262144) (719527/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (2755/1024) (14247/262144) (by norm_num) hx4
  have hc4r : (-4618185217/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-218728791/250000000) := cos_encl2 _ (2755/1024) (isub (-4618185217/5000000000) (-218728791/250000000) (imul_py (-4499703217/5000000000) (-224652891/250000000) pt30.1 hd4.1 (by norm_num)) (imul_px (-59241/2500000) (59241/2500000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3864585363/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4849223961/10000000000) := sin_encl2 _ (2755/1024) (iadd (3864585363/10000000000) (4849223961/10000000000) (imul_nn (544210629/1250000000) (1090031073/2500000000) pt30.2 hd4.1 (by norm_num)) (imul_nx (-489099669/10000000000) (489099669/10000000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4618185217/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-218728791/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3864585363/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4849223961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-4234895919/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-29428511/80000000) := imul_px (-4234895919/10000000000) (-29428511/80000000) hp4 hc4 (by norm_num)
  have hi4 : (1624857437/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1111689863/5000000000) := imul_nn (1624857437/10000000000) (1111689863/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (412095553/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1504219279/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3678876201/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (8789008841/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp60 rp61 h1 h2
  have hx5r : (1031649701869660047/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (207134659330383213/6400000000000000) := imul_nn (1031649701869660047/32000000000000000) (207134659330383213/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (863107/1048576) (995453/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1815/2048) (66173/1048576) (by norm_num) hx5
  have hc5r : (5821886141/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6812257161/10000000000) := cos_encl2 _ (1815/2048) (isub (5821886141/10000000000) (6812257161/10000000000) (imul_nn (315538793/500000000) (3161683721/5000000000) pt33.1 hd5.1 (by norm_num)) (imul_px (-488889719/10000000000) (488889719/10000000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (3666229143/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8145988293/10000000000) := sin_encl2 _ (1815/2048) (iadd (3666229143/5000000000) (8145988293/10000000000) (imul_nn (3865755069/5000000000) (7746936441/10000000000) pt33.2 hd5.1 (by norm_num)) (imul_px (-99762963/2500000000) (99762963/2500000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (5821886141/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (6812257161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (3666229143/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (8145988293/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (2129155063/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2754993269/10000000000) := imul_nn (2129155063/10000000000) (2754993269/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1340797493/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3294376943/10000000000) := imul_nn (1340797493/5000000000) (3294376943/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (151101491/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5763431827/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2509836847/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1510423223/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp62 rp63 h1 h2
  have hx6r : (1148517819774584561/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (461198887379530443/12800000000000000) := imul_nn (1148517819774584561/32000000000000000) (461198887379530443/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (4692641/1048576) (4839775/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (9309/2048) (73567/1048576) (by norm_num) hx6
  have hc6r : (-117693551/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-966117599/10000000000) := cos_encl2 _ (9309/2048) (isub (-117693551/500000000) (-966117599/10000000000) (imul_py (-831019783/5000000000) (-1657949053/10000000000) pt36.1 hd6.1 (by norm_num)) (imul_nx (-345915727/5000000000) (345915727/5000000000) pt36.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-623595059/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-388801517/400000000) := sin_encl2 _ (9309/2048) (iadd (-623595059/625000000) (-388801517/400000000) (imul_py (-9860913979/10000000000) (-983664489/1000000000) pt36.2 hd6.1 (by norm_num)) (imul_nx (-23321393/2000000000) (23321393/2000000000) pt36.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-117693551/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-966117599/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-623595059/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-388801517/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-859157473/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-63054379/2000000000) := imul_px (-859157473/10000000000) (-63054379/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3641772047/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-3171927289/10000000000) := imul_px (-3641772047/10000000000) (-3171927289/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1459189901/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1362039983/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (6397575341/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1782291699/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7r : (1247328405543856939/32000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (626096590458833637/16000000000000000) := imul_nn (1247328405543856939/32000000000000000) (626096590458833637/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (335517/262144) (375395/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (2777/2048) (19939/262144) (by norm_num) hx7
  have hc7r : (1382610827/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1437515363/5000000000) := cos_encl2 _ (2777/2048) (isub (1382610827/10000000000) (1437515363/5000000000) (imul_nn (1062868671/5000000000) (2131904211/10000000000) pt39.1 hd7.1 (by norm_num)) (imul_px (-148625303/2000000000) (148625303/2000000000) pt39.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9579689811/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2483065493/2500000000) := sin_encl2 _ (2777/2048) (iadd (9579689811/10000000000) (2483065493/2500000000) (imul_nn (2435461277/2500000000) (390804267/400000000) pt39.2 hd7.1 (by norm_num)) (imul_px (-162155297/10000000000) (162155297/10000000000) pt39.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1382610827/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1437515363/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9579689811/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2483065493/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (409744797/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (962221513/10000000000) := imul_nn (409744797/10000000000) (962221513/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1419498527/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (831037739/2500000000) := imul_nn (1419498527/5000000000) (831037739/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (3328124599/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1282076289/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1847314479/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12235609451/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp66 rp67 h1 h2
  have hx8r : (1332922028216175541/32000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2676241264143095649/64000000000000000) := imul_nn (1332922028216175541/32000000000000000) (2676241264143095649/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (259175/65536) (269849/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (4133/1024) (5337/65536) (by norm_num) hx8
  have hc8r : (-689391321/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-175090113/312500000) := cos_encl2 _ (4133/1024) (isub (-689391321/1000000000) (-175090113/312500000) (imul_py (-250351009/400000000) (-6238021601/10000000000) pt42.1 hd8.1 (by norm_num)) (imul_nx (-127027597/2000000000) (127027597/2000000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-8308904199/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7263661391/10000000000) := sin_encl2 _ (4133/1024) (iadd (-8308904199/10000000000) (-7263661391/10000000000) (imul_py (-1559842719/2000000000) (-1554670399/2000000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-127422651/2500000000) (127422651/2500000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-689391321/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-175090113/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-8308904199/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7263661391/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-42806323/200000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1527495993/10000000000) := imul_px (-42806323/200000000) (-1527495993/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-257962079/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1980268453/10000000000) := imul_px (-257962079/1000000000) (-1980268453/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1187808449/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1220721363/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1331390321/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5127670499/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp68 rp69 h1 h2
  have hx9r : (352105238517979261/8000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2827828031032861857/64000000000000000) := imul_nn (352105238517979261/8000000000000000) (2827828031032861857/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (32351/1048576) (212385/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (239/2048) (90017/1048576) (by norm_num) hx9
  have hc9r : (9795430457/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10031939131/10000000000) := cos_encl2 _ (239/2048) (isub (9795430457/10000000000) (10031939131/10000000000) (imul_nn (4947692941/5000000000) (4965991853/5000000000) pt45.1 hd9.1 (by norm_num)) (imul_px (-3998217/400000000) (3998217/400000000) pt45.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (61484943/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (252121899/1250000000) := sin_encl2 _ (239/2048) (iadd (61484943/2000000000) (252121899/1250000000) (imul_nn (1160054737/10000000000) (116434517/1000000000) pt45.2 hd9.1 (by norm_num)) (imul_px (-426315011/5000000000) (426315011/5000000000) pt45.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (9795430457/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (10031939131/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (61484943/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (252121899/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2480971289/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1457450019/5000000000) := imul_nn (2480971289/10000000000) (1457450019/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1557281/200000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (293028147/5000000000) := imul_nn (1557281/200000000) (293028147/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1834389869/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (779778549/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1346963131/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2710349323/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-213220697/625000000) (-1375792401/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (134906776089/10000000000) (218013723669/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (22328741601/10000000000) (13117050171/5000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (76911993269/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (24287203161/1000000000) := iadd (76911993269/5000000000) (24287203161/1000000000) (iadd (131495244937/10000000000) (54159482817/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (36745122063/5000000000) (39202148147/2500000000) hT hS9 (by norm_num)
  have f2 := imul_py (-1185777829/2500000000) (-252555587/1000000000) hM hI9 (by norm_num)
  have f3 := icmul (14015529/200000000) (2637253323/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (1414825867/200000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (80425463727/5000000000) := isub (1414825867/200000000) (80425463727/5000000000) (isub (19003949999/2500000000) (5048490747/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1275268767/10000000000) (-930364233/10000000000) hM hr9 (by norm_num)
  have u2 := imul_nn (1559714251/10000000000) (2946306447/2500000000) hT hi9 (by norm_num)
  have hY := iadd (71111371/2500000000) (2170972311/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (12424239033/2500000000) (1831775561/312500000) hT hr9 (by norm_num)
  have v2 := imul_py (-256399629/10000000000) (-14599509/5000000000) hM hi9 (by norm_num)
  have hYI := isub (994523103/200000000) (58873217581/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4046604003907/10000000000) (-411097/1024) hm hsq (by norm_num)
  have hwi := imul_nn (641/256) (1287/256) hT h2s (by norm_num)
  have g1 := imul_py (-294886154119/2500000000) (-62250967651/625000000) hw hr9 (by norm_num)
  have g2 := imul_nn (194964281/10000000000) (2946306447/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-235869930439/2000000000) (-993069175969/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1553029879/2500000000) (1831775561/1250000000) hwi hr9 (by norm_num)
  have g4 := imul_py (-118576887291/5000000000) (-31259450549/10000000000) hw hi9 (by norm_num)
  have hZI := isub (7494314013/2000000000) (25180797907/1000000000) g3 g4 (by norm_num)
  have hPR2 : (137476651573/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (116767361953/5000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (41651643541/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (138319405241/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (137476651573/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (41651643541/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (9/16) (5/8) (1287/64) (4874821/16777216) (137476651573/10000000000) (41651643541/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1287/64) ≤ t) (h4 : t ≤ (323/16)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1287/64) ≤ t ∧ t ≤ (323/16) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (446040210689725509/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (111943269660574691/8000000000000000) := imul_nn (446040210689725509/32000000000000000) (111943269660574691/8000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1438947/1048576) (1495837/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1433/1024) (28445/1048576) (by norm_num) hx2
  have hc2r : (35937981/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (493185941/2500000000) := cos_encl2 _ (1433/1024) (isub (35937981/250000000) (493185941/2500000000) (imul_nn (1704817747/10000000000) (1705445257/10000000000) pt70.1 hd2.1 (by norm_num)) (imul_px (-267298507/10000000000) (267298507/10000000000) pt70.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (98036101/100000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (154683809/156250000) := sin_encl2 _ (1433/1024) (iadd (98036101/100000000) (154683809/156250000) (imul_nn (1231234271/1250000000) (2463374927/2500000000) pt70.2 hd2.1 (by norm_num)) (imul_px (-11566017/2500000000) (11566017/2500000000) pt70.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (35937981/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (493185941/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (98036101/100000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (154683809/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (60836497/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (697470411/5000000000) := imul_nn (60836497/625000000) (697470411/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (265531799/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (7000191749/10000000000) := imul_nn (265531799/400000000) (7000191749/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (685836497/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5697470411/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (265531799/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (7000191749/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (706957007757329043/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (354851769240086677/16000000000000000) := imul_nn (706957007757329043/32000000000000000) (354851769240086677/16000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1700059/524288) (1745189/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (6729/2048) (22565/524288) (by norm_num) hx3
  have hc3r : (-622388083/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9825473839/10000000000) := cos_encl2 _ (6729/2048) (isub (-622388083/625000000) (-9825473839/10000000000) (imul_py (-9896424577/10000000000) (-988725859/1000000000) pt71.1 hd3.1 (by norm_num)) (imul_nx (-61784751/10000000000) (61784751/10000000000) pt71.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1861477327/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1008276931/10000000000) := sin_encl2 _ (6729/2048) (iadd (-1861477327/10000000000) (-1008276931/10000000000) (imul_py (-1435541923/10000000000) (-286842467/2000000000) pt71.2 hd3.1 (by norm_num)) (imul_nx (-106483851/2500000000) (106483851/2500000000) pt71.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-622388083/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9825473839/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1861477327/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1008276931/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2874688257/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5296301449/10000000000) := imul_px (-2874688257/5000000000) (-5296301449/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-4298899/40000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-271749671/5000000000) := imul_px (-4298899/40000000) (-271749671/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2612003719/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6098639373/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (222542809/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6456692407/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (892080421380049473/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (22388653932100597/800000000000000) := imul_nn (892080421380049473/32000000000000000) (22388653932100597/800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2877895/1048576) (2991673/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1433/512) (56889/1048576) (by norm_num) hx4
  have hc4r : (-30001979/31250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2305522043/2500000000) := cos_encl2 _ (1433/512) (isub (-30001979/31250000) (-2305522043/2500000000) (imul_py (-294321603/312500000) (-2351107539/2500000000) pt72.1 hd4.1 (by norm_num)) (imul_px (-5698187/312500000) (5698187/312500000) pt72.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2844998509/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3871896871/10000000000) := sin_encl2 _ (1433/512) (iadd (2844998509/10000000000) (3871896871/10000000000) (imul_nn (3355974513/10000000000) (3360920867/10000000000) pt72.2 hd4.1 (by norm_num)) (imul_nx (-127744001/2500000000) (127744001/2500000000) pt72.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-30001979/31250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2305522043/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2844998509/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3871896871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-960063557/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-4228344721/10000000000) := imul_px (-960063557/2000000000) (-4228344721/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1304437151/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (967974449/5000000000) := imul_nn (1304437151/10000000000) (967974449/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (423689653/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (467573663/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (429250461/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1678528261/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (2071346593301485929/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (51984844571650177/1600000000000000) := imul_nn (2071346593301485929/64000000000000000) (51984844571650177/1600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (994919/1048576) (1126809/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (259/256) (65945/1048576) (by norm_num) hx5
  have hc5r : (952081633/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5837191551/10000000000) := cos_encl2 _ (259/256) (isub (952081633/2000000000) (5837191551/10000000000) (imul_nn (5293555273/10000000000) (5304044443/10000000000) pt73.1 hd5.1 (by norm_num)) (imul_px (-133286777/2500000000) (133286777/2500000000) pt73.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (2031777707/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4405509463/5000000000) := sin_encl2 _ (259/256) (iadd (2031777707/2500000000) (4405509463/5000000000) (imul_nn (264396327/312500000) (847744729/1000000000) pt73.2 hd5.1 (by norm_num)) (imul_px (-83392909/2500000000) (83392909/2500000000) pt73.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (952081633/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (5837191551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (2031777707/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4405509463/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (962594517/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1305236217/5000000000) := imul_nn (962594517/5000000000) (1305236217/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (65734803/200000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3940408983/10000000000) := imul_nn (65734803/200000000) (3940408983/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2348878687/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2240383543/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5077373763/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (770815643/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (2305994436895304727/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (115747661712189847/3200000000000000) := imul_nn (2305994436895304727/64000000000000000) (115747661712189847/3200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (4839065/1048576) (4986215/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (9595/2048) (73575/1048576) (by norm_num) hx6
  have hc6r : (-243668421/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (428806699/10000000000) := cos_encl2 _ (9595/2048) (isub (-243668421/2500000000) (428806699/10000000000) (imul_py (-68317461/2500000000) (-272597141/10000000000) pt74.1 hd6.1 (by norm_num)) (imul_nx (-2191887/31250000) (2191887/31250000) pt74.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1251929987/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9952483511/10000000000) := sin_encl2 _ (9595/2048) (iadd (-1251929987/1250000000) (-9952483511/10000000000) (imul_py (-9996265483/10000000000) (-2492914481/2500000000) pt74.2 hd6.1 (by norm_num)) (imul_nx (-19174413/10000000000) (19174413/10000000000) pt74.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-243668421/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (428806699/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1251929987/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9952483511/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-99477249/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (8752983/500000000) := imul_px (-99477249/2500000000) (8752983/500000000) hp6 hc6 (by norm_num)
  have hi6 : (-4088787559/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-145305219/400000000) := imul_px (-4088787559/10000000000) (-145305219/400000000) hp6 hs6 (by norm_num)
  have hS6 : (1950969691/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2327913373/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (6065959967/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (8700419813/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7r : (2504386361832985773/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (157132244536288473/4000000000000000) := imul_nn (2504386361832985773/64000000000000000) (157132244536288473/4000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (375303/262144) (415225/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (193/128) (19961/262144) (by norm_num) hx7
  have hc7r : (-33086173/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1389363823/10000000000) := cos_encl2 _ (193/128) (isub (-33086173/2500000000) (1389363823/10000000000) (imul_nn (156899301/2500000000) (629421927/10000000000) pt75.1 hd7.1 (by norm_num)) (imul_px (-94992737/1250000000) (94992737/1250000000) pt75.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2475827837/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2005619837/2000000000) := sin_encl2 _ (193/128) (iadd (2475827837/2500000000) (2005619837/2000000000) (imul_nn (9951238789/10000000000) (311880367/312500000) pt75.2 hd7.1 (by norm_num)) (imul_px (-47927441/10000000000) (47927441/10000000000) pt75.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-33086173/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1389363823/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2475827837/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2005619837/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-50021611/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (131282591/2500000000) := imul_px (-50021611/10000000000) (131282591/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1657229373/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (118445833/312500000) := imul_nn (1657229373/5000000000) (118445833/312500000) hp7 hs7 (by norm_num)
  have hS7 : (23761851/125000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (518095711/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (9380418713/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12490686469/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp43 rp44 h1 h2
  have hx8r : (2676241264140745587/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (671659617962874821/16000000000000000) := imul_nn (2676241264140745587/64000000000000000) (671659617962874821/16000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (2158421/524288) (2243755/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (4299/1024) (42667/524288) (by norm_num) hx8
  have hc8r : (-5626514597/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2096521347/5000000000) := cos_encl2 _ (4299/1024) (isub (-5626514597/10000000000) (-2096521347/5000000000) (imul_py (-49179213/100000000) (-4901635991/10000000000) pt76.1 hd8.1 (by norm_num)) (imul_nx (-708593297/10000000000) (708593297/10000000000) pt76.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1821470197/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8278068849/10000000000) := sin_encl2 _ (4299/1024) (iadd (-1821470197/2000000000) (-8278068849/10000000000) (imul_py (-4353563199/5000000000) (-2169573359/2500000000) pt76.2 hd8.1 (by norm_num)) (imul_nx (-400224587/10000000000) (400224587/10000000000) pt76.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-5626514597/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2096521347/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1821470197/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8278068849/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-994637059/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1301790159/10000000000) := imul_px (-994637059/5000000000) (-1301790159/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-3219936123/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2570045037/10000000000) := imul_px (-3219936123/10000000000) (-2570045037/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-44163019/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3879166951/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (616048259/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1240080179/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp46 rp47 h1 h2
  have hx9r : (706957007757627627/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (709703538479886853/16000000000000000) := imul_nn (706957007757627627/16000000000000000) (709703538479886853/16000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (53087/262144) (98209/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (591/2048) (22561/262144) (by norm_num) hx9
  have hc9r : (9306078813/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4915715073/5000000000) := cos_encl2 _ (591/2048) (isub (9306078813/10000000000) (4915715073/5000000000) (imul_nn (9551002891/10000000000) (2396626517/2500000000) pt77.1 hd9.1 (by norm_num)) (imul_px (-122462039/5000000000) (122462039/5000000000) pt77.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (1005135113/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3670904051/10000000000) := sin_encl2 _ (591/2048) (iadd (1005135113/5000000000) (3670904051/10000000000) (imul_nn (2835317389/10000000000) (355732111/1250000000) pt77.2 hd9.1 (by norm_num)) (imul_px (-825047163/10000000000) (825047163/10000000000) pt77.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (9306078813/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4915715073/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (1005135113/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3670904051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2703989857/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (655428989/2000000000) := imul_nn (2703989857/10000000000) (655428989/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (292053743/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (305908817/2500000000) := imul_nn (292053743/5000000000) (305908817/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (2615663819/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (894538987/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1686147519/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (111442767/100000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp49 rp50 h1 h2
  have hx10r : (296342701468213257/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (371867492518682487/8000000000000000) := imul_nn (296342701468213257/6400000000000000) (371867492518682487/8000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2433867/1048576) (2622645/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (2469/1024) (94389/1048576) (by norm_num) hx10
  have hc10r : (-804927689/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1704474597/2500000000) := cos_encl2 _ (2469/1024) (isub (-804927689/1000000000) (-1704474597/2500000000) (imul_py (-931084587/1250000000) (-3709249291/5000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-300300097/5000000000) (300300097/5000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5974587537/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (917828133/1250000000) := sin_encl2 _ (2469/1024) (iadd (5974587537/10000000000) (917828133/1250000000) (imul_nn (3322545169/5000000000) (6672122263/10000000000) pt78.2 hd10.1 (by norm_num)) (imul_nx (-670502801/10000000000) (670502801/10000000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-804927689/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1704474597/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5974587537/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (917828133/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-159087877/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-373405111/2000000000) := imul_px (-159087877/625000000) (-373405111/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (327218359/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2321943/10000000) := imul_nn (327218359/2000000000) (2321943/10000000) hp10 hs10 (by norm_num)
  have hS10 : (70257787/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5289286341/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (8380681871/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (134662197/100000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp52 rp53 h1 h2
  have hx11r : (1543045608045148779/32000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (774520173114161949/16000000000000000) := imul_nn (1543045608045148779/32000000000000000) (774520173114161949/16000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (4443721/1048576) (4640183/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (8871/2048) (98231/1048576) (by norm_num) hx11
  have hc11r : (-458674227/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2831067197/10000000000) := cos_encl2 _ (8871/2048) (isub (-458674227/1000000000) (-2831067197/10000000000) (imul_py (-3717059977/10000000000) (-370074949/1000000000) pt79.1 hd11.1 (by norm_num)) (imul_nx (-869682293/10000000000) (869682293/10000000000) pt79.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-9631720601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8894553319/10000000000) := sin_encl2 _ (8871/2048) (iadd (-9631720601/10000000000) (-8894553319/10000000000) (imul_py (-9283505003/10000000000) (-9242768917/10000000000) pt79.2 hd11.1 (by norm_num)) (imul_nx (-174107799/5000000000) (174107799/5000000000) pt79.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-458674227/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2831067197/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-9631720601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8894553319/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1382955389/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-734795659/10000000000) := imul_px (-1382955389/10000000000) (-734795659/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-726018551/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-2308556707/10000000000) := imul_px (-726018551/2500000000) (-2308556707/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-656348801/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2277245341/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (5476607667/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (11157662993/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp81 rp82 h1 h2
  have hx12r : (3198074858275950081/64000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (802624847881812439/16000000000000000) := imul_nn (3198074858275950081/64000000000000000) (802624847881812439/16000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 7 (6278013/1048576) (6482051/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (12461/2048) (102019/1048576) (by norm_num) hx12
  have hc12r : (9564753593/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9995278687/10000000000) := cos_encl2 _ (12461/2048) (isub (9564753593/10000000000) (9995278687/10000000000) (imul_nn (1951363411/2000000000) (392128609/400000000) pt80.1 hd12.1 (by norm_num)) (imul_nx (-96031731/5000000000) (96031731/5000000000) pt80.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-731964507/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1010948341/10000000000) := sin_encl2 _ (12461/2048) (iadd (-731964507/2500000000) (-1010948341/10000000000) (imul_py (-493518697/2500000000) (-1964731581/10000000000) pt80.2 hd12.1 (by norm_num)) (imul_px (-23844581/250000000) (23844581/250000000) pt80.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (9564753593/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (9995278687/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-731964507/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1010948341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (2363927177/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (721347539/2500000000) := imul_nn (2363927177/10000000000) (721347539/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-845200319/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-49971141/2000000000) := imul_px (-845200319/10000000000) (-49971141/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (42049183/400000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3719940419/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1157851837/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1363475911/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-3719940419/10000000000) (-459912939/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (46567353569/5000000000) (220201359627/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (7091781531/2500000000) (2164042617/625000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (117781892843/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (3179576607/125000000) := iadd (117781892843/10000000000) (3179576607/125000000) (iadd (89414766719/10000000000) (6866920209/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10569784867/5000000000) (75096297209/5000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-1363475911/2500000000) (-1013120357/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (-2535600957/2500000000) (-149913423/500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (6541019727/2500000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (16578890189/1000000000) := isub (6541019727/2500000000) (16578890189/1000000000) (isub (1447863153/625000000) (77823249031/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-721347539/5000000000) (-1034218139/10000000000) hM hr12 (by norm_num)
  have u2 := imul_px (-106640509/62500000) (-5024442067/10000000000) hT hi12 (by norm_num)
  have hY := iadd (-9252588259/5000000000) (-3029330103/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (23768549037/5000000000) (2329952551/400000000) hT hr12 (by norm_num)
  have v2 := imul_nx (10931187/1000000000) (2641251/62500000) hM hi12 (by norm_num)
  have hYI := isub (23557248957/5000000000) (11627900381/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-104401/256) (-2023028564453/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (323/128) hT h2s (by norm_num)
  have g1 := imul_py (-23534188881/200000000) (-956458440671/10000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-106640509/500000000) (0) hwi hi12 (by norm_num)
  have hZ := iadd (-117884225423/1000000000) (-956458440671/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (3640550861/5000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (101093045641/10000000000) (21542909791/625000000) hw hi12 (by norm_num)
  have hZI := isub (-21542909791/625000000) (-93811943919/10000000000) g3 g4 (by norm_num)
  have hPR2 : (56312409201/5000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (51395328863/2000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-5299328689/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (141580181101/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (56312409201/5000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 12 σ t (1/2) (9/16) (323/16) (151349/524288) (56312409201/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1287/64) ≤ t) (h4 : t ≤ (323/16)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1287/64) ≤ t ∧ t ≤ (323/16) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp54 rp55 h1 h2
  have hx2r : (446040210689725509/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (111943269660574691/8000000000000000) := imul_nn (446040210689725509/32000000000000000) (111943269660574691/8000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1438947/1048576) (1495837/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1433/1024) (28445/1048576) (by norm_num) hx2
  have hc2r : (35937981/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (493185941/2500000000) := cos_encl2 _ (1433/1024) (isub (35937981/250000000) (493185941/2500000000) (imul_nn (1704817747/10000000000) (1705445257/10000000000) pt70.1 hd2.1 (by norm_num)) (imul_px (-267298507/10000000000) (267298507/10000000000) pt70.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (98036101/100000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (154683809/156250000) := sin_encl2 _ (1433/1024) (iadd (98036101/100000000) (154683809/156250000) (imul_nn (1231234271/1250000000) (2463374927/2500000000) pt70.2 hd2.1 (by norm_num)) (imul_px (-11566017/2500000000) (11566017/2500000000) pt70.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (35937981/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (493185941/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (98036101/100000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (154683809/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (932115677/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (667899919/5000000000) := imul_nn (932115677/10000000000) (667899919/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (3178426561/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3351703117/5000000000) := imul_nn (3178426561/5000000000) (3351703117/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (10932115677/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5667899919/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3178426561/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3351703117/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp56 rp57 h1 h2
  have hx3r : (706957007757329043/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (354851769240086677/16000000000000000) := imul_nn (706957007757329043/32000000000000000) (354851769240086677/16000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1700059/524288) (1745189/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (6729/2048) (22565/524288) (by norm_num) hx3
  have hc3r : (-622388083/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9825473839/10000000000) := cos_encl2 _ (6729/2048) (isub (-622388083/625000000) (-9825473839/10000000000) (imul_py (-9896424577/10000000000) (-988725859/1000000000) pt71.1 hd3.1 (by norm_num)) (imul_nx (-61784751/10000000000) (61784751/10000000000) pt71.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1861477327/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1008276931/10000000000) := sin_encl2 _ (6729/2048) (iadd (-1861477327/10000000000) (-1008276931/10000000000) (imul_py (-1435541923/10000000000) (-286842467/2000000000) pt71.2 hd3.1 (by norm_num)) (imul_nx (-106483851/2500000000) (106483851/2500000000) pt71.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-622388083/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9825473839/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1861477327/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1008276931/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5367853859/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4944843673/10000000000) := imul_px (-5367853859/10000000000) (-4944843673/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1003407131/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-507433217/10000000000) := imul_px (-1003407131/10000000000) (-507433217/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2782130909/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1278191233/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5353445991/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6195973017/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp58 rp59 h1 h2
  have hx4r : (892080421380049473/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (22388653932100597/800000000000000) := imul_nn (892080421380049473/32000000000000000) (22388653932100597/800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2877895/1048576) (2991673/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1433/512) (56889/1048576) (by norm_num) hx4
  have hc4r : (-30001979/31250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2305522043/2500000000) := cos_encl2 _ (1433/512) (isub (-30001979/31250000) (-2305522043/2500000000) (imul_py (-294321603/312500000) (-2351107539/2500000000) pt72.1 hd4.1 (by norm_num)) (imul_px (-5698187/312500000) (5698187/312500000) pt72.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2844998509/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3871896871/10000000000) := sin_encl2 _ (1433/512) (iadd (2844998509/10000000000) (3871896871/10000000000) (imul_nn (3355974513/10000000000) (3360920867/10000000000) pt72.2 hd4.1 (by norm_num)) (imul_nx (-127744001/2500000000) (127744001/2500000000) pt72.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-30001979/31250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2305522043/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2844998509/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3871896871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-2200955613/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-31019273/80000000) := imul_px (-2200955613/5000000000) (-31019273/80000000) hp4 hc4 (by norm_num)
  have hi4 : (1196174117/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1775273131/10000000000) := imul_nn (1196174117/10000000000) (1775273131/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1135108/9765625) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15709669/62500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1637405027/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1992811537/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp60 rp61 h1 h2
  have hx5r : (2071346593301485929/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (51984844571650177/1600000000000000) := imul_nn (2071346593301485929/64000000000000000) (51984844571650177/1600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (994919/1048576) (1126809/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (259/256) (65945/1048576) (by norm_num) hx5
  have hc5r : (952081633/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5837191551/10000000000) := cos_encl2 _ (259/256) (isub (952081633/2000000000) (5837191551/10000000000) (imul_nn (5293555273/10000000000) (5304044443/10000000000) pt73.1 hd5.1 (by norm_num)) (imul_px (-133286777/2500000000) (133286777/2500000000) pt73.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (2031777707/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4405509463/5000000000) := sin_encl2 _ (259/256) (iadd (2031777707/2500000000) (4405509463/5000000000) (imul_nn (264396327/312500000) (847744729/1000000000) pt73.2 hd5.1 (by norm_num)) (imul_px (-83392909/2500000000) (83392909/2500000000) pt73.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (952081633/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (5837191551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (2031777707/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4405509463/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1740955921/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1180330033/5000000000) := imul_nn (1740955921/10000000000) (1180330033/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2972211883/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3563326701/10000000000) := imul_nn (2972211883/10000000000) (3563326701/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2903306513/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2437103553/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9521831991/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (11534572849/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp62 rp63 h1 h2
  have hx6r : (2305994436895304727/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (115747661712189847/3200000000000000) := imul_nn (2305994436895304727/64000000000000000) (115747661712189847/3200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (4839065/1048576) (4986215/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (9595/2048) (73575/1048576) (by norm_num) hx6
  have hc6r : (-243668421/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (428806699/10000000000) := cos_encl2 _ (9595/2048) (isub (-243668421/2500000000) (428806699/10000000000) (imul_py (-68317461/2500000000) (-272597141/10000000000) pt74.1 hd6.1 (by norm_num)) (imul_nx (-2191887/31250000) (2191887/31250000) pt74.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1251929987/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9952483511/10000000000) := sin_encl2 _ (9595/2048) (iadd (-1251929987/1250000000) (-9952483511/10000000000) (imul_py (-9996265483/10000000000) (-2492914481/2500000000) pt74.2 hd6.1 (by norm_num)) (imul_nx (-19174413/10000000000) (19174413/10000000000) pt74.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-243668421/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (428806699/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1251929987/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9952483511/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-355753639/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (156513453/10000000000) := imul_px (-355753639/10000000000) (156513453/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-456951547/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1623890477/5000000000) := imul_px (-456951547/1250000000) (-1623890477/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1273776437/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5030720559/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1173243923/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1657358379/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7r : (2504386361832985773/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (157132244536288473/4000000000000000) := imul_nn (2504386361832985773/64000000000000000) (157132244536288473/4000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (375303/262144) (415225/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (193/128) (19961/262144) (by norm_num) hx7
  have hc7r : (-33086173/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1389363823/10000000000) := cos_encl2 _ (193/128) (isub (-33086173/2500000000) (1389363823/10000000000) (imul_nn (156899301/2500000000) (629421927/10000000000) pt75.1 hd7.1 (by norm_num)) (imul_px (-94992737/1250000000) (94992737/1250000000) pt75.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2475827837/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2005619837/2000000000) := sin_encl2 _ (193/128) (iadd (2475827837/2500000000) (2005619837/2000000000) (imul_nn (9951238789/10000000000) (311880367/312500000) pt75.2 hd7.1 (by norm_num)) (imul_px (-47927441/10000000000) (47927441/10000000000) pt75.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-33086173/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1389363823/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2475827837/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2005619837/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-44293409/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (92999059/2000000000) := imul_px (-44293409/10000000000) (92999059/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (733726047/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1678112981/5000000000) := imul_nn (733726047/2500000000) (1678112981/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (500651893/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2747857927/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (8801123803/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (11643017857/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp66 rp67 h1 h2
  have hx8r : (2676241264140745587/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (671659617962874821/16000000000000000) := imul_nn (2676241264140745587/64000000000000000) (671659617962874821/16000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (2158421/524288) (2243755/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (4299/1024) (42667/524288) (by norm_num) hx8
  have hc8r : (-5626514597/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2096521347/5000000000) := cos_encl2 _ (4299/1024) (isub (-5626514597/10000000000) (-2096521347/5000000000) (imul_py (-49179213/100000000) (-4901635991/10000000000) pt76.1 hd8.1 (by norm_num)) (imul_nx (-708593297/10000000000) (708593297/10000000000) pt76.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1821470197/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8278068849/10000000000) := sin_encl2 _ (4299/1024) (iadd (-1821470197/2000000000) (-8278068849/10000000000) (imul_py (-4353563199/5000000000) (-2169573359/2500000000) pt76.2 hd8.1 (by norm_num)) (imul_nx (-400224587/10000000000) (400224587/10000000000) pt76.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-5626514597/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2096521347/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1821470197/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8278068849/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-43670843/250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-571567817/5000000000) := imul_px (-43670843/250000000) (-571567817/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2827510269/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2256823069/10000000000) := imul_px (-2827510269/10000000000) (-2256823069/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (151285149/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (217629011/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2986806767/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2346548697/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp68 rp69 h1 h2
  have hx9r : (706957007757627627/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (709703538479886853/16000000000000000) := imul_nn (706957007757627627/16000000000000000) (709703538479886853/16000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (53087/262144) (98209/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (591/2048) (22561/262144) (by norm_num) hx9
  have hc9r : (9306078813/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4915715073/5000000000) := cos_encl2 _ (591/2048) (isub (9306078813/10000000000) (4915715073/5000000000) (imul_nn (9551002891/10000000000) (2396626517/2500000000) pt77.1 hd9.1 (by norm_num)) (imul_px (-122462039/5000000000) (122462039/5000000000) pt77.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (1005135113/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3670904051/10000000000) := sin_encl2 _ (591/2048) (iadd (1005135113/5000000000) (3670904051/10000000000) (imul_nn (2835317389/10000000000) (355732111/1250000000) pt77.2 hd9.1 (by norm_num)) (imul_px (-825047163/10000000000) (825047163/10000000000) pt77.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (9306078813/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4915715073/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (1005135113/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3670904051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2357029071/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2856639751/10000000000) := imul_nn (2357029071/10000000000) (2856639751/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (101831619/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (133328141/1250000000) := imul_nn (101831619/2000000000) (133328141/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (97295463/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7209219971/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6482771629/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2613204979/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp83 rp84 h1 h2
  have hx10r : (296342701468213257/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (371867492518682487/8000000000000000) := imul_nn (296342701468213257/6400000000000000) (371867492518682487/8000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2433867/1048576) (2622645/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (2469/1024) (94389/1048576) (by norm_num) hx10
  have hc10r : (-804927689/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1704474597/2500000000) := cos_encl2 _ (2469/1024) (isub (-804927689/1000000000) (-1704474597/2500000000) (imul_py (-931084587/1250000000) (-3709249291/5000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-300300097/5000000000) (300300097/5000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5974587537/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (917828133/1250000000) := sin_encl2 _ (2469/1024) (iadd (5974587537/10000000000) (917828133/1250000000) (imul_nn (3322545169/5000000000) (6672122263/10000000000) pt78.2 hd10.1 (by norm_num)) (imul_nx (-670502801/10000000000) (670502801/10000000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-804927689/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1704474597/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5974587537/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (917828133/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1102115429/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1616777323/10000000000) := imul_px (-1102115429/5000000000) (-1616777323/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (28335939/200000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2010719841/10000000000) := imul_nn (28335939/200000000) (2010719841/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (454611979/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (699055331/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7899568579/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (12463539757/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-2446693659/10000000000) (-42619873/1250000000) hM hS10 (by norm_num)
  have e2 := imul_nn (158855386893/10000000000) (50321541769/2000000000) hT hI10 (by norm_num)
  have e3 := icmul (-1102115429/500000000) (-1616777323/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (67183192327/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (235098976631/10000000000) := iadd (67183192327/5000000000) (235098976631/10000000000) (iadd (78204346617/5000000000) (251266749861/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1828392553/1000000000) (112897435957/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-1363199661/2500000000) (-2962338217/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (28335939/20000000) (2010719841/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (1139065337/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (104182265101/10000000000) := isub (1139065337/10000000000) (104182265101/10000000000) (isub (21246263747/10000000000) (118350234601/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (75786437/1250000000) (964351001/10000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (14245450583/5000000000) (40591406791/10000000000) hT hi10 (by norm_num)
  have hY := iadd (14548596331/5000000000) (1298617431/312500000) u1 u2 (by norm_num)
  have v1 := imul_px (-22248955223/5000000000) (-32512381479/10000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-879689931/10000000000) (-66412357/1250000000) hM hi10 (by norm_num)
  have hYI := isub (-4396661159/1000000000) (-7908172887/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-104399/256) (-2022989501953/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1287/512) (323/64) hT h2s (by norm_num)
  have g1 := imul_nx (163536177571/2500000000) (449452143251/5000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (712272529/2000000000) (5073925849/5000000000) hwi hi10 (by norm_num)
  have hZ := iadd (657706072929/10000000000) (4545260691/50000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2781119403/2500000000) (-1016011921/2500000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-12812325481/156250000) (-573233071249/10000000000) hw hi10 (by norm_num)
  have hZI := isub (562108593637/10000000000) (8159247831/100000000) g3 g4 (by norm_num)
  have hPR2 : (119069389699/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (45625162957/2000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (21639649391/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (132964944089/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (119069389699/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (21639649391/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (9/16) (5/8) (323/16) (1148577/4194304) (119069389699/10000000000) (21639649391/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (641/32) ≤ t) (h4 : t ≤ (1287/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (641/32) ≤ t ∧ t ≤ (1287/64) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (222153671369163987/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (446040210690896679/32000000000000000) := imul_nn (222153671369163987/16000000000000000) (446040210690896679/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (691033/524288) (719527/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2755/2048) (14247/524288) (by norm_num) hx2
  have hc2r : (1971050461/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2501586721/10000000000) := cos_encl2 _ (2755/2048) (isub (1971050461/10000000000) (2501586721/10000000000) (imul_nn (89436227/400000000) (2236731507/10000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-132427607/5000000000) (132427607/5000000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (605141411/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9807423031/10000000000) := sin_encl2 _ (2755/2048) (iadd (605141411/625000000) (9807423031/10000000000) (imul_nn (9743043509/10000000000) (4873321049/5000000000) pt24.2 hd2.1 (by norm_num)) (imul_px (-60780933/10000000000) (60780933/10000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (1971050461/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2501586721/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (605141411/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9807423031/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (1171993343/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (811039327/5000000000) := imul_nn (1171993343/10000000000) (811039327/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2878553217/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (254373137/400000000) := imul_nn (2878553217/5000000000) (254373137/400000000) hp2 hs2 (by norm_num)
  have hS2 : (11171993343/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5811039327/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2878553217/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (254373137/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (352105238517830549/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1413914015517001713/64000000000000000) := imul_nn (352105238517830549/16000000000000000) (1413914015517001713/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (827473/262144) (850095/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (6553/2048) (11311/262144) (by norm_num) hx3
  have hc3r : (-2502044863/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-994876419/1000000000) := cos_encl2 _ (6553/2048) (isub (-2502044863/2500000000) (-994876419/1000000000) (imul_py (-2495779587/2500000000) (-4986912647/5000000000) pt27.1 hd3.1 (by norm_num)) (imul_nx (-1566319/625000000) (1566319/625000000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-252892179/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990481/200000000) := sin_encl2 _ (6553/2048) (iadd (-252892179/2500000000) (-2990481/200000000) (imul_py (-290408359/5000000000) (-36267253/625000000) pt27.2 hd3.1 (by norm_num)) (imul_nx (-215375999/5000000000) (215375999/5000000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2502044863/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-994876419/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-252892179/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2990481/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1259199123/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4364435289/10000000000) := imul_px (-1259199123/2500000000) (-4364435289/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-509090169/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-16398721/2500000000) := imul_px (-509090169/10000000000) (-16398721/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (6135196851/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1451528673/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1049603253/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6293733541/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (444307342738626039/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (89208042138122193/3200000000000000) := imul_nn (444307342738626039/16000000000000000) (89208042138122193/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (691033/262144) (719527/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (2755/1024) (14247/262144) (by norm_num) hx4
  have hc4r : (-4618185217/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-218728791/250000000) := cos_encl2 _ (2755/1024) (isub (-4618185217/5000000000) (-218728791/250000000) (imul_py (-4499703217/5000000000) (-224652891/250000000) pt30.1 hd4.1 (by norm_num)) (imul_px (-59241/2500000) (59241/2500000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3864585363/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4849223961/10000000000) := sin_encl2 _ (2755/1024) (iadd (3864585363/10000000000) (4849223961/10000000000) (imul_nn (544210629/1250000000) (1090031073/2500000000) pt30.2 hd4.1 (by norm_num)) (imul_nx (-489099669/10000000000) (489099669/10000000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4618185217/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-218728791/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3864585363/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4849223961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-970854207/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-309329087/1000000000) := imul_px (-970854207/2500000000) (-309329087/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (1366336659/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (509712069/2500000000) := imul_nn (1366336659/10000000000) (509712069/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2251780023/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (832870499/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1653588231/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (8332581817/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (1031649701869660047/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (207134659330383213/6400000000000000) := imul_nn (1031649701869660047/32000000000000000) (207134659330383213/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (863107/1048576) (995453/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1815/2048) (66173/1048576) (by norm_num) hx5
  have hc5r : (5821886141/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6812257161/10000000000) := cos_encl2 _ (1815/2048) (isub (5821886141/10000000000) (6812257161/10000000000) (imul_nn (315538793/500000000) (3161683721/5000000000) pt33.1 hd5.1 (by norm_num)) (imul_px (-488889719/10000000000) (488889719/10000000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (3666229143/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8145988293/10000000000) := sin_encl2 _ (1815/2048) (iadd (3666229143/5000000000) (8145988293/10000000000) (imul_nn (3865755069/5000000000) (7746936441/10000000000) pt33.2 hd5.1 (by norm_num)) (imul_px (-99762963/2500000000) (99762963/2500000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (5821886141/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (6812257161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (3666229143/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (8145988293/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (870574531/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (622837827/2500000000) := imul_nn (870574531/5000000000) (622837827/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (438583049/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (186194881/625000000) := imul_nn (438583049/2000000000) (186194881/625000000) hp5 hs5 (by norm_num)
  have hS5 : (798585817/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (6655703803/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8807268169/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (11311699913/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (1148517819774584561/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (461198887379530443/12800000000000000) := imul_nn (1148517819774584561/32000000000000000) (461198887379530443/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (4692641/1048576) (4839775/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (9309/2048) (73567/1048576) (by norm_num) hx6
  have hc6r : (-117693551/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-966117599/10000000000) := cos_encl2 _ (9309/2048) (isub (-117693551/500000000) (-966117599/10000000000) (imul_py (-831019783/5000000000) (-1657949053/10000000000) pt36.1 hd6.1 (by norm_num)) (imul_nx (-345915727/5000000000) (345915727/5000000000) pt36.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-623595059/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-388801517/400000000) := sin_encl2 _ (9309/2048) (iadd (-623595059/625000000) (-388801517/400000000) (imul_py (-9860913979/10000000000) (-983664489/1000000000) pt36.2 hd6.1 (by norm_num)) (imul_nx (-23321393/2000000000) (23321393/2000000000) pt36.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-117693551/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-966117599/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-623595059/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-388801517/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-19203409/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-126004569/5000000000) := imul_px (-19203409/250000000) (-126004569/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3255954361/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2535445361/10000000000) := imul_px (-3255954361/10000000000) (-2535445361/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (128991709/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1280738933/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (346957113/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1097031819/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (1247328405543856939/32000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (626096590458833637/16000000000000000) := imul_nn (1247328405543856939/32000000000000000) (626096590458833637/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (335517/262144) (375395/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (2777/2048) (19939/262144) (by norm_num) hx7
  have hc7r : (1382610827/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1437515363/5000000000) := cos_encl2 _ (2777/2048) (isub (1382610827/10000000000) (1437515363/5000000000) (imul_nn (1062868671/5000000000) (2131904211/10000000000) pt39.1 hd7.1 (by norm_num)) (imul_px (-148625303/2000000000) (148625303/2000000000) pt39.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9579689811/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2483065493/2500000000) := sin_encl2 _ (2777/2048) (iadd (9579689811/10000000000) (2483065493/2500000000) (imul_nn (2435461277/2500000000) (390804267/400000000) pt39.2 hd7.1 (by norm_num)) (imul_px (-162155297/10000000000) (162155297/10000000000) pt39.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1382610827/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1437515363/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9579689811/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2483065493/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (321274419/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (852033013/10000000000) := imul_nn (321274419/10000000000) (852033013/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1113006359/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (735871709/2500000000) := imul_nn (1113006359/5000000000) (735871709/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (443258393/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3627863839/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3888663263/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2929935347/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (1332922028216175541/32000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2676241264143095649/64000000000000000) := imul_nn (1332922028216175541/32000000000000000) (2676241264143095649/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (259175/65536) (269849/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (4133/1024) (5337/65536) (by norm_num) hx8
  have hc8r : (-689391321/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-175090113/312500000) := cos_encl2 _ (4133/1024) (isub (-689391321/1000000000) (-175090113/312500000) (imul_py (-250351009/400000000) (-6238021601/10000000000) pt42.1 hd8.1 (by norm_num)) (imul_nx (-127027597/2000000000) (127027597/2000000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-8308904199/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7263661391/10000000000) := sin_encl2 _ (4133/1024) (iadd (-8308904199/10000000000) (-7263661391/10000000000) (imul_py (-1559842719/2000000000) (-1554670399/2000000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-127422651/2500000000) (127422651/2500000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-689391321/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-175090113/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-8308904199/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7263661391/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1879467261/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-294465113/2500000000) := imul_px (-1879467261/10000000000) (-294465113/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-283154011/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-763497877/5000000000) := imul_px (-283154011/1250000000) (-763497877/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1666599883/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3038933613/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2756047219/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5096372817/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (352105238517979261/8000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2827828031032861857/64000000000000000) := imul_nn (352105238517979261/8000000000000000) (2827828031032861857/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (32351/1048576) (212385/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (239/2048) (90017/1048576) (by norm_num) hx9
  have hc9r : (9795430457/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10031939131/10000000000) := cos_encl2 _ (239/2048) (isub (9795430457/10000000000) (10031939131/10000000000) (imul_nn (4947692941/5000000000) (4965991853/5000000000) pt45.1 hd9.1 (by norm_num)) (imul_px (-3998217/400000000) (3998217/400000000) pt45.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (61484943/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (252121899/1250000000) := sin_encl2 _ (239/2048) (iadd (61484943/2000000000) (252121899/1250000000) (imul_nn (1160054737/10000000000) (116434517/1000000000) pt45.2 hd9.1 (by norm_num)) (imul_px (-426315011/5000000000) (426315011/5000000000) pt45.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (9795430457/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (10031939131/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (61484943/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (252121899/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1885129879/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1270438413/5000000000) := imul_nn (1885129879/10000000000) (1270438413/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (7395483/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (12771423/250000000) := imul_nn (7395483/1250000000) (12771423/250000000) hp9 hs9 (by norm_num)
  have hS9 : (1775864881/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2154686013/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2785629151/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (5351801277/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-161601451/500000000) (-22198311/250000000) hM hS9 (by norm_num)
  have e2 := imul_nn (111599267861/10000000000) (21524275761/1000000000) hT hI9 (by norm_num)
  have e3 := icmul (16966168911/10000000000) (11433945717/5000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (15666675969/1250000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (59305679151/2500000000) := iadd (15666675969/1250000000) (59305679151/2500000000) (iadd (108367238841/10000000000) (21435482517/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14229117359/2000000000) (173317556171/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-2006925479/5000000000) (-55712583/400000000) hM hI9 (by norm_num)
  have f3 := icmul (66559347/1250000000) (114942807/250000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (6794068909/1000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (176798932353/10000000000) := isub (6794068909/1000000000) (176798932353/10000000000) (isub (7253840137/1000000000) (177331407129/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-95282881/1000000000) (-471282469/10000000000) hM hr9 (by norm_num)
  have u2 := imul_nn (23702523/200000000) (80257917/78125000) hT hi9 (by norm_num)
  have hY := iadd (11614867/500000000) (9801730907/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2360094243/625000000) (51095444923/10000000000) hT hr9 (by norm_num)
  have v2 := imul_py (-38314269/2000000000) (-7395483/5000000000) hM hi9 (by norm_num)
  have hYI := isub (18888149427/5000000000) (12821754067/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4046682128907/10000000000) (-411041/1024) hm hsq (by norm_num)
  have hwi := imul_nn (641/128) (1287/128) hT h2s (by norm_num)
  have g1 := imul_py (-1028212084353/10000000000) (-756704756439/10000000000) hw hr9 (by norm_num)
  have g2 := imul_nn (296281537/10000000000) (80257917/156250000) hwi hi9 (by norm_num)
  have hZ := iadd (-16061184419/156250000) (-751568249751/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2360094243/2500000000) (12773861231/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_py (-10336377843/500000000) (-4638438/1953125) hw hi9 (by norm_num)
  have hZI := isub (8297294883/2500000000) (116137639661/5000000000) g3 g4 (by norm_num)
  have hPR2 : (110914803383/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (230147602659/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (42604488173/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (160061479957/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (110914803383/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (42604488173/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (5/8) (3/4) (1287/64) (132791/524288) (110914803383/10000000000) (42604488173/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1287/64) ≤ t) (h4 : t ≤ (323/16)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1287/64) ≤ t ∧ t ≤ (323/16) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (446040210689725509/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (111943269660574691/8000000000000000) := imul_nn (446040210689725509/32000000000000000) (111943269660574691/8000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1438947/1048576) (1495837/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1433/1024) (28445/1048576) (by norm_num) hx2
  have hc2r : (35937981/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (493185941/2500000000) := cos_encl2 _ (1433/1024) (isub (35937981/250000000) (493185941/2500000000) (imul_nn (1704817747/10000000000) (1705445257/10000000000) pt70.1 hd2.1 (by norm_num)) (imul_px (-267298507/10000000000) (267298507/10000000000) pt70.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (98036101/100000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (154683809/156250000) := sin_encl2 _ (1433/1024) (iadd (98036101/100000000) (154683809/156250000) (imul_nn (1231234271/1250000000) (2463374927/2500000000) pt70.2 hd2.1 (by norm_num)) (imul_px (-11566017/2500000000) (11566017/2500000000) pt70.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (35937981/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (493185941/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (98036101/100000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (154683809/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (170950771/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1279166347/10000000000) := imul_nn (170950771/2000000000) (1279166347/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2914630043/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (6419204003/10000000000) := imul_nn (2914630043/5000000000) (6419204003/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2170950771/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (11279166347/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2914630043/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (6419204003/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (706957007757329043/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (354851769240086677/16000000000000000) := imul_nn (706957007757329043/32000000000000000) (354851769240086677/16000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1700059/524288) (1745189/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (6729/2048) (22565/524288) (by norm_num) hx3
  have hc3r : (-622388083/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9825473839/10000000000) := cos_encl2 _ (6729/2048) (isub (-622388083/625000000) (-9825473839/10000000000) (imul_py (-9896424577/10000000000) (-988725859/1000000000) pt71.1 hd3.1 (by norm_num)) (imul_nx (-61784751/10000000000) (61784751/10000000000) pt71.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1861477327/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1008276931/10000000000) := sin_encl2 _ (6729/2048) (iadd (-1861477327/10000000000) (-1008276931/10000000000) (imul_py (-1435541923/10000000000) (-286842467/2000000000) pt71.2 hd3.1 (by norm_num)) (imul_nx (-106483851/2500000000) (106483851/2500000000) pt71.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-622388083/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9825473839/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1861477327/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1008276931/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5011648127/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4310348897/10000000000) := imul_px (-5011648127/10000000000) (-4310348897/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-468410989/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-88464443/2000000000) := imul_px (-468410989/5000000000) (-88464443/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (91298527/156250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (139376349/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1223109527/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1494220447/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (892080421380049473/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (22388653932100597/800000000000000) := imul_nn (892080421380049473/32000000000000000) (22388653932100597/800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2877895/1048576) (2991673/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1433/512) (56889/1048576) (by norm_num) hx4
  have hc4r : (-30001979/31250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2305522043/2500000000) := cos_encl2 _ (1433/512) (isub (-30001979/31250000) (-2305522043/2500000000) (imul_py (-294321603/312500000) (-2351107539/2500000000) pt72.1 hd4.1 (by norm_num)) (imul_px (-5698187/312500000) (5698187/312500000) pt72.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2844998509/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3871896871/10000000000) := sin_encl2 _ (1433/512) (iadd (2844998509/10000000000) (3871896871/10000000000) (imul_nn (3355974513/10000000000) (3360920867/10000000000) pt72.2 hd4.1 (by norm_num)) (imul_nx (-127744001/2500000000) (127744001/2500000000) pt72.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-30001979/31250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2305522043/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2844998509/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3871896871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-807314109/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-3260499111/10000000000) := imul_px (-807314109/2000000000) (-3260499111/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1005858427/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1627932701/10000000000) := imul_nn (1005858427/10000000000) (1627932701/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1806535183/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3708318339/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1179659307/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7604814489/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (2071346593301485929/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (51984844571650177/1600000000000000) := imul_nn (2071346593301485929/64000000000000000) (51984844571650177/1600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (994919/1048576) (1126809/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (259/256) (65945/1048576) (by norm_num) hx5
  have hc5r : (952081633/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5837191551/10000000000) := cos_encl2 _ (259/256) (isub (952081633/2000000000) (5837191551/10000000000) (imul_nn (5293555273/10000000000) (5304044443/10000000000) pt73.1 hd5.1 (by norm_num)) (imul_px (-133286777/2500000000) (133286777/2500000000) pt73.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (2031777707/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4405509463/5000000000) := sin_encl2 _ (259/256) (iadd (2031777707/2500000000) (4405509463/5000000000) (imul_nn (264396327/312500000) (847744729/1000000000) pt73.2 hd5.1 (by norm_num)) (imul_px (-83392909/2500000000) (83392909/2500000000) pt73.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (952081633/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (5837191551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (2031777707/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4405509463/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (711846643/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (266844279/1250000000) := imul_nn (711846643/5000000000) (266844279/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (2430571649/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1611165213/5000000000) := imul_nn (2430571649/10000000000) (1611165213/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (3230228469/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5843072571/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1041108523/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2165428983/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (2305994436895304727/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (115747661712189847/3200000000000000) := imul_nn (2305994436895304727/64000000000000000) (115747661712189847/3200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (4839065/1048576) (4986215/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (9595/2048) (73575/1048576) (by norm_num) hx6
  have hc6r : (-243668421/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (428806699/10000000000) := cos_encl2 _ (9595/2048) (isub (-243668421/2500000000) (428806699/10000000000) (imul_py (-68317461/2500000000) (-272597141/10000000000) pt74.1 hd6.1 (by norm_num)) (imul_nx (-2191887/31250000) (2191887/31250000) pt74.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1251929987/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9952483511/10000000000) := sin_encl2 _ (9595/2048) (iadd (-1251929987/1250000000) (-9952483511/10000000000) (imul_py (-9996265483/10000000000) (-2492914481/2500000000) pt74.2 hd6.1 (by norm_num)) (imul_nx (-19174413/10000000000) (19174413/10000000000) pt74.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-243668421/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (428806699/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1251929987/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9952483511/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-159032141/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (139932059/10000000000) := imul_px (-159032141/5000000000) (139932059/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-653665683/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1298039079/5000000000) := imul_px (-653665683/2000000000) (-1298039079/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2912164187/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (598300463/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5060539769/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (8231066757/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (2504386361832985773/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (157132244536288473/4000000000000000) := imul_nn (2504386361832985773/64000000000000000) (157132244536288473/4000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (375303/262144) (415225/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (193/128) (19961/262144) (by norm_num) hx7
  have hc7r : (-33086173/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1389363823/10000000000) := cos_encl2 _ (193/128) (isub (-33086173/2500000000) (1389363823/10000000000) (imul_nn (156899301/2500000000) (629421927/10000000000) pt75.1 hd7.1 (by norm_num)) (imul_px (-94992737/1250000000) (94992737/1250000000) pt75.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2475827837/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2005619837/2000000000) := sin_encl2 _ (193/128) (iadd (2475827837/2500000000) (2005619837/2000000000) (imul_nn (9951238789/10000000000) (311880367/312500000) pt75.2 hd7.1 (by norm_num)) (imul_px (-47927441/10000000000) (47927441/10000000000) pt75.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-33086173/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1389363823/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2475827837/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2005619837/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-39221163/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (205873251/5000000000) := imul_px (-39221163/10000000000) (205873251/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (460242397/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1485944391/5000000000) := imul_nn (460242397/2000000000) (1485944391/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (179558939/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1598687783/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3680875877/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (11202955539/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (2676241264140745587/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (671659617962874821/16000000000000000) := imul_nn (2676241264140745587/64000000000000000) (671659617962874821/16000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (2158421/524288) (2243755/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (4299/1024) (42667/524288) (by norm_num) hx8
  have hc8r : (-5626514597/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2096521347/5000000000) := cos_encl2 _ (4299/1024) (isub (-5626514597/10000000000) (-2096521347/5000000000) (imul_py (-49179213/100000000) (-4901635991/10000000000) pt76.1 hd8.1 (by norm_num)) (imul_nx (-708593297/10000000000) (708593297/10000000000) pt76.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1821470197/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8278068849/10000000000) := sin_encl2 _ (4299/1024) (iadd (-1821470197/2000000000) (-8278068849/10000000000) (imul_py (-4353563199/5000000000) (-2169573359/2500000000) pt76.2 hd8.1 (by norm_num)) (imul_nx (-400224587/10000000000) (400224587/10000000000) pt76.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-5626514597/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2096521347/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1821470197/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8278068849/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1533940109/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-881478093/10000000000) := imul_px (-1533940109/10000000000) (-881478093/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-620727571/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-43506213/250000000) := imul_px (-620727571/2500000000) (-43506213/250000000) hp8 hs8 (by norm_num)
  have hS8 : (267800583/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5513273039/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (487884147/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (9462707019/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (706957007757627627/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (709703538479886853/16000000000000000) := imul_nn (706957007757627627/16000000000000000) (709703538479886853/16000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (53087/262144) (98209/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (591/2048) (22561/262144) (by norm_num) hx9
  have hc9r : (9306078813/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4915715073/5000000000) := cos_encl2 _ (591/2048) (isub (9306078813/10000000000) (4915715073/5000000000) (imul_nn (9551002891/10000000000) (2396626517/2500000000) pt77.1 hd9.1 (by norm_num)) (imul_px (-122462039/5000000000) (122462039/5000000000) pt77.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (1005135113/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3670904051/10000000000) := sin_encl2 _ (591/2048) (iadd (1005135113/5000000000) (3670904051/10000000000) (imul_nn (2835317389/10000000000) (355732111/1250000000) pt77.2 hd9.1 (by norm_num)) (imul_px (-825047163/10000000000) (825047163/10000000000) pt77.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (9306078813/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4915715073/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (1005135113/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3670904051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1790954191/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (498018433/2000000000) := imul_nn (1790954191/10000000000) (498018433/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (193438179/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (37190477/400000000) := imul_nn (193438179/5000000000) (37190477/400000000) hp9 hs9 (by norm_num)
  have hS9 : (1564978553/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2000841301/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1316429457/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (649529309/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp85 rp86 h1 h2
  have hx10r : (296342701468213257/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (371867492518682487/8000000000000000) := imul_nn (296342701468213257/6400000000000000) (371867492518682487/8000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2433867/1048576) (2622645/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (2469/1024) (94389/1048576) (by norm_num) hx10
  have hc10r : (-804927689/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1704474597/2500000000) := cos_encl2 _ (2469/1024) (isub (-804927689/1000000000) (-1704474597/2500000000) (imul_py (-931084587/1250000000) (-3709249291/5000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-300300097/5000000000) (300300097/5000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5974587537/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (917828133/1250000000) := sin_encl2 _ (2469/1024) (iadd (5974587537/10000000000) (917828133/1250000000) (imul_nn (3322545169/5000000000) (6672122263/10000000000) pt78.2 hd10.1 (by norm_num)) (imul_nx (-670502801/10000000000) (670502801/10000000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-804927689/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1704474597/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5974587537/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (917828133/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1908785371/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1212411703/10000000000) := imul_px (-1908785371/10000000000) (-1212411703/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1062447611/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (870605863/5000000000) := imul_nn (1062447611/10000000000) (870605863/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (244234347/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6790953501/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6328165439/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1213368067/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp87 rp88 h1 h2
  have hx11r : (1543045608045148779/32000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (774520173114161949/16000000000000000) := imul_nn (1543045608045148779/32000000000000000) (774520173114161949/16000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (4443721/1048576) (4640183/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (8871/2048) (98231/1048576) (by norm_num) hx11
  have hc11r : (-458674227/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2831067197/10000000000) := cos_encl2 _ (8871/2048) (isub (-458674227/1000000000) (-2831067197/10000000000) (imul_py (-3717059977/10000000000) (-370074949/1000000000) pt79.1 hd11.1 (by norm_num)) (imul_nx (-869682293/10000000000) (869682293/10000000000) pt79.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-9631720601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8894553319/10000000000) := sin_encl2 _ (8871/2048) (iadd (-9631720601/10000000000) (-8894553319/10000000000) (imul_py (-9283505003/10000000000) (-9242768917/10000000000) pt79.2 hd11.1 (by norm_num)) (imul_nx (-174107799/5000000000) (174107799/5000000000) pt79.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-458674227/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2831067197/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-9631720601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8894553319/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-204957677/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-468711167/10000000000) := imul_px (-204957677/2000000000) (-468711167/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-134497357/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-235613/1600000) := imul_px (-134497357/625000000) (-235613/1600000) hp11 hs11 (by norm_num)
  have hS11 : (3927667/200000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3161121167/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (4176207727/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (533054971/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-592710219/2500000000) (-49095837/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (4199046363/500000000) (107610472271/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (-2254534447/2000000000) (-5155822837/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (70337414149/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (52504006467/2500000000) := iadd (70337414149/10000000000) (52504006467/2500000000) (iadd (5100630399/625000000) (43034369741/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (987286607/2500000000) (63815133559/5000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-3997912283/10000000000) (-1044051931/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (-1479470927/625000000) (-2591743/1600000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (21191592109/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (155299714233/10000000000) := isub (21191592109/10000000000) (155299714233/10000000000) (isub (4993198359/10000000000) (131628179401/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (117177791/10000000000) (76859129/2000000000) hM hr11 (by norm_num)
  have u2 := imul_px (-43442646311/10000000000) (-14806344287/5000000000) hT hi11 (by norm_num)
  have hY := iadd (-1083136713/250000000) (-29228392929/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-20687915523/10000000000) (-9425488623/10000000000) hT hr11 (by norm_num)
  have v2 := imul_nx (11504541/312500000) (403492071/5000000000) hM hi11 (by norm_num)
  have hYI := isub (-4298979933/2000000000) (-1958726787/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-104401/256) (-2022716064453/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1287/256) (323/32) hT h2s (by norm_num)
  have g1 := imul_nx (37922784283/2000000000) (208962758169/5000000000) hw hr11 (by norm_num)
  have g2 := imul_px (-5430330789/2500000000) (-7403172143/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (167892598259/10000000000) (82104468839/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5171978881/5000000000) (-471274431/2000000000) hwi hr11 (by norm_num)
  have g4 := imul_nx (595722750117/10000000000) (87760366051/1000000000) hw hi11 (by norm_num)
  have hZI := isub (-27748363071/312500000) (-18689972571/312500000) g3 g4 (by norm_num)
  have hPR2 : (21555881059/2500000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (7337149309/312500000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (968076659/500000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (1292130093/80000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (21555881059/2500000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (968076659/500000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (5/8) (3/4) (323/16) (3748433/16777216) (21555881059/2500000000) (968076659/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (159/8) ≤ t) (h4 : t ≤ (641/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (159/8) ≤ t ∧ t ≤ (641/32) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp90 rp91 h1 h2
  have hx2r : (55105200854441613/4000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (222153671369747297/16000000000000000) := imul_nn (55105200854441613/4000000000000000) (222153671369747297/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1268701/1048576) (1382435/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2589/2048) (56867/1048576) (by norm_num) hx2
  have hc2r : (499413289/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3535563113/10000000000) := cos_encl2 _ (2589/2048) (isub (499413289/2000000000) (3535563113/10000000000) (imul_nn (3014095269/10000000000) (3018534289/10000000000) pt89.1 hd2.1 (by norm_num)) (imul_px (-64628603/1250000000) (64628603/1250000000) pt89.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2338955147/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9697246407/10000000000) := sin_encl2 _ (2589/2048) (iadd (2338955147/2500000000) (9697246407/10000000000) (imul_nn (9519523543/10000000000) (2383385863/2500000000) pt89.2 hd2.1 (by norm_num)) (imul_px (-32740591/2000000000) (32740591/2000000000) pt89.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (499413289/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3535563113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2338955147/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9697246407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (1361534703/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (210225897/1000000000) := imul_nn (1361534703/10000000000) (210225897/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (637661967/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2883009381/5000000000) := imul_nn (637661967/1250000000) (2883009381/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (11361534703/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1210225897/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (637661967/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2883009381/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp93 rp94 h1 h2
  have hx3r : (87339676949040651/4000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (704210477036828359/32000000000000000) := imul_nn (87339676949040651/4000000000000000) (704210477036828359/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1565189/524288) (1655291/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (3145/1024) (45051/524288) (by norm_num) hx3
  have hc3r : (-1254457237/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-154345463/156250000) := cos_encl2 _ (3145/1024) (isub (-1254457237/1250000000) (-154345463/156250000) (imul_py (-9975297203/10000000000) (-397538813/400000000) pt92.1 hd3.1 (by norm_num)) (imul_px (-60360693/10000000000) (60360693/10000000000) pt92.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-157293391/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (155961389/1000000000) := sin_encl2 _ (3145/1024) (iadd (-157293391/10000000000) (155961389/1000000000) (imul_nn (699863581/10000000000) (351228459/5000000000) pt92.2 hd3.1 (by norm_num)) (imul_nx (-214289243/2500000000) (214289243/2500000000) pt92.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1254457237/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-154345463/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-157293391/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (155961389/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-880511557/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1888698271/5000000000) := imul_px (-880511557/2000000000) (-1888698271/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-34501637/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (85523669/1250000000) := imul_px (-34501637/5000000000) (85523669/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (3479488459/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2081215607/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2516146231/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3225104057/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp96 rp97 h1 h2
  have hx4r : (110210401708957161/4000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (44430734273920999/1600000000000000) := imul_nn (110210401708957161/4000000000000000) (44430734273920999/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2537403/1048576) (2764869/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (2589/1024) (113733/1048576) (by norm_num) hx4
  have hc4r : (-4400976177/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7505324761/10000000000) := cos_encl2 _ (2589/1024) (isub (-4400976177/5000000000) (-7505324761/10000000000) (imul_py (-163553803/200000000) (-1625917393/2000000000) pt95.1 hd4.1 (by norm_num)) (imul_px (-156065551/2500000000) (156065551/2500000000) pt95.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (241731177/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6642452517/10000000000) := sin_encl2 _ (2589/1024) (iadd (241731177/500000000) (6642452517/10000000000) (imul_nn (22350041/39062500) (5755465561/10000000000) pt95.2 hd4.1 (by norm_num)) (imul_nx (-221746739/2500000000) (221746739/2500000000) pt95.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4400976177/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-7505324761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (241731177/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (6642452517/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-3111961357/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-446269087/2000000000) := imul_px (-3111961357/10000000000) (-446269087/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (287468311/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2348462559/10000000000) := imul_nn (287468311/2000000000) (2348462559/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3847015561/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6093516993/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6469634017/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (8798670673/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp99 rp100 h1 h2
  have hx5r : (255900628076873553/8000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (103164970187082859/3200000000000000) := imul_nn (255900628076873553/8000000000000000) (103164970187082859/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (299577/524288) (431559/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (357/512) (65991/524288) (by norm_num) hx5
  have hc5r : (6797055867/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8474236113/10000000000) := cos_encl2 _ (357/512) (isub (6797055867/10000000000) (8474236113/10000000000) (imul_nn (3802641697/5000000000) (3833004293/5000000000) pt98.1 hd5.1 (by norm_num)) (imul_px (-808227527/10000000000) (808227527/10000000000) pt98.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (5405470263/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1846535783/2500000000) := sin_encl2 _ (357/512) (iadd (5405470263/10000000000) (1846535783/2500000000) (imul_nn (6370374233/10000000000) (3210619581/5000000000) pt98.2 hd5.1 (by norm_num)) (imul_px (-96490397/1000000000) (96490397/1000000000) pt98.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (6797055867/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (8474236113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (5405470263/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1846535783/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (41558689/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (253438879/1000000000) := imul_nn (41558689/250000000) (253438879/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (1322009187/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2208972951/10000000000) := imul_nn (1322009187/10000000000) (2208972951/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (5509363121/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8627905783/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1947910801/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1375955453/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp102 rp103 h1 h2
  have hx6r : (284889755607112239/8000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (229703563955150749/6400000000000000) := imul_nn (284889755607112239/8000000000000000) (229703563955150749/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (4399079/1048576) (4693017/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (8879/2048) (146969/1048576) (by norm_num) hx6
  have hc6r : (-4983974451/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2341407273/10000000000) := cos_encl2 _ (8879/2048) (isub (-4983974451/10000000000) (-2341407273/10000000000) (imul_py (-3680768019/10000000000) (-728922741/2000000000) pt101.1 hd6.1 (by norm_num)) (imul_nx (-40725201/312500000) (40725201/312500000) pt101.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4906926207/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-108634079/125000000) := sin_encl2 _ (8879/2048) (iadd (-4906926207/5000000000) (-108634079/125000000) (imul_py (-581122119/625000000) (-920662483/1000000000) pt101.2 hd6.1 (by norm_num)) (imul_nx (-51589851/1000000000) (51589851/1000000000) pt101.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-4983974451/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2341407273/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4906926207/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-108634079/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-650028809/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-488196041/10000000000) := imul_px (-650028809/5000000000) (-488196041/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-127995977/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-906031649/5000000000) := imul_px (-127995977/500000000) (-906031649/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (4209305503/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4069854871/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (326982729/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4597790163/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp105 rp106 h1 h2
  have hx7r : (309399713699646261/8000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (311832101386256691/8000000000000000) := imul_nn (309399713699646261/8000000000000000) (311832101386256691/8000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1023251/1048576) (1342189/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1155/1024) (159469/1048576) (by norm_num) hx7
  have hc7r : (2861658831/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5659410299/10000000000) := cos_encl2 _ (1155/1024) (isub (2861658831/10000000000) (5659410299/10000000000) (imul_nn (4235756049/10000000000) (4285313081/10000000000) pt104.1 hd7.1 (by norm_num)) (imul_px (-687048609/5000000000) (687048609/5000000000) pt104.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8279065153/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2421746531/2500000000) := sin_encl2 _ (1155/1024) (iadd (8279065153/10000000000) (2421746531/2500000000) (imul_nn (178615639/200000000) (9035269327/10000000000) pt104.2 hd7.1 (by norm_num)) (imul_px (-651716797/10000000000) (651716797/10000000000) pt104.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2861658831/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (5659410299/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8279065153/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2421746531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (130345713/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1315067159/10000000000) := imul_nn (130345713/2500000000) (1315067159/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1508412729/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (562736957/2500000000) := imul_nn (1508412729/10000000000) (562736957/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (946137671/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9454776901/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6740136393/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5723264077/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1181847113/5000000000) (-147834011/2500000000) hM hS7 (by norm_num)
  have e2 := imul_nn (13396021081/1000000000) (45857653417/2000000000) hT hI7 (by norm_num)
  have e3 := icmul (912419991/2500000000) (9205470113/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (33811549137/2500000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (118951200577/5000000000) := iadd (33811549137/2500000000) (118951200577/5000000000) (iadd (16449564573/1250000000) (228696931041/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18804486211/2000000000) (189390999799/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-2861632039/10000000000) (-842517049/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (10558889103/10000000000) (3939158699/2500000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (19777078327/2500000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (36338748547/2000000000) := isub (19777078327/2500000000) (36338748547/2000000000) (isub (11858118513/1250000000) (96126315919/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-32876679/1000000000) (-8146607/1250000000) hM hr7 (by norm_num)
  have u2 := imul_nn (7494925747/2500000000) (1127232467/250000000) hT hi7 (by norm_num)
  have hY := iadd (14825468099/5000000000) (351750983/78125000) u1 u2 (by norm_num)
  have v1 := imul_nn (10362484183/10000000000) (26342439029/10000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-562736957/10000000000) (-188551591/10000000000) hM hi7 (by norm_num)
  have hYI := isub (5275517887/5000000000) (13452587993/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-7/32) (-3/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-411105/1024) (-25287/64) hm hsq (by norm_num)
  have hwi := imul_nn (159/16) (1923/128) hT h2s (by norm_num)
  have g1 := imul_py (-4124684787/78125000) (-206003252789/10000000000) hw hr7 (by norm_num)
  have g2 := imul_nn (7494925747/5000000000) (3381697401/1000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-256484900621/5000000000) (-172186278779/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (5181242091/10000000000) (2469603659/1250000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-451843704507/5000000000) (-595988010597/10000000000) hw hi7 (by norm_num)
  have hZI := isub (37573078293/625000000) (461722119143/5000000000) g3 g4 (by norm_num)
  have hPR2 : (106627350287/10000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (221027096403/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (18203125533/2500000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (93705804319/5000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (106627350287/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (18203125533/2500000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (3/4) (7/8) (641/32) (974623/4194304) (106627350287/10000000000) (18203125533/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

end RB2_GX_c3
end EM

#print axioms EM.RB2_GX_c3.tile0
#print axioms EM.RB2_GX_c3.tile1
#print axioms EM.RB2_GX_c3.tile2
#print axioms EM.RB2_GX_c3.tile3
#print axioms EM.RB2_GX_c3.tile4
#print axioms EM.RB2_GX_c3.tile5
#print axioms EM.RB2_GX_c3.tile6
#print axioms EM.RB2_GX_c3.tile7
