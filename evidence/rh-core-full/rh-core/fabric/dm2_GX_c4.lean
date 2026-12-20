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
namespace RB2_GX_c4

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

theorem pt0 : ((188658393/625000000) ≤ Real.cos (2589/2048) ∧ Real.cos (2589/2048) ≤ (3018534289/10000000000)) ∧ ((9533543451/10000000000) ≤ Real.sin (2589/2048) ∧ Real.sin (2589/2048) ≤ (2383385863/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 8 8 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 7 8 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-9975297203/10000000000) ≤ Real.cos (3145/1024) ∧ Real.cos (3145/1024) ≤ (-4987648601/5000000000)) ∧ ((702456917/10000000000) ≤ Real.sin (3145/1024) ∧ Real.sin (3145/1024) ≤ (351228459/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 8 8 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (6415625/16777216) :=
  rpow_hi 3 (by norm_num) (7/8) 7 8 (6415625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-163553803/200000000) ≤ Real.cos (2589/1024) ∧ Real.cos (2589/1024) ≤ (-8177690149/10000000000)) ∧ ((143886639/250000000) ≤ Real.sin (2589/1024) ∧ Real.sin (2589/1024) ≤ (5755465561/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 8 8 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (4987899/16777216) :=
  rpow_hi 4 (by norm_num) (7/8) 7 8 (4987899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((1533201717/2000000000) ≤ Real.cos (357/512) ∧ Real.cos (357/512) ≤ (3833004293/5000000000)) ∧ ((6421239161/10000000000) ≤ Real.sin (357/512) ∧ Real.sin (357/512) ≤ (3210619581/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 8 8 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1025797/4194304) :=
  rpow_hi 5 (by norm_num) (7/8) 7 8 (1025797/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-3680768019/10000000000) ≤ Real.cos (8879/2048) ∧ Real.cos (8879/2048) ≤ (-1840384009/5000000000)) ∧ ((-581122119/625000000) ≤ Real.sin (8879/2048) ∧ Real.sin (8879/2048) ≤ (-9297953903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 8 8 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3498145/16777216) :=
  rpow_hi 6 (by norm_num) (7/8) 7 8 (3498145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((984709421/5000000000) ≤ Real.cos (2811/2048) ∧ Real.cos (2811/2048) ≤ (1969418843/10000000000)) ∧ ((4902075821/5000000000) ≤ Real.sin (2811/2048) ∧ Real.sin (2811/2048) ≤ (9804151643/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 7 8 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 6 8 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4974477247/5000000000) ≤ Real.cos (6641/2048) ∧ Real.cos (6641/2048) ≤ (-9948954493/10000000000)) ∧ ((-201822149/2000000000) ≤ Real.sin (6641/2048) ∧ Real.sin (6641/2048) ≤ (-126138843/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 7 8 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 6 8 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-1152798899/1250000000) ≤ Real.cos (5621/2048) ∧ Real.cos (5621/2048) ≤ (-9222391191/10000000000)) ∧ ((3866199777/10000000000) ≤ Real.sin (5621/2048) ∧ Real.sin (5621/2048) ≤ (1933099889/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 7 8 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 6 8 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((45524631/78125000) ≤ Real.cos (1943/2048) ∧ Real.cos (1943/2048) ≤ (5827152769/10000000000)) ∧ ((4063381923/5000000000) ≤ Real.sin (1943/2048) ∧ Real.sin (1943/2048) ≤ (8126763847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 7 8 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 6 8 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-970018369/10000000000) ≤ Real.cos (2363/512) ∧ Real.cos (2363/512) ≤ (-15156537/156250000)) ∧ ((-398113681/400000000) ≤ Real.sin (2363/512) ∧ Real.sin (2363/512) ≤ (-1244105253/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 7 8 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 6 8 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((10798707/78125000) ≤ Real.cos (2933/2048) ∧ Real.cos (2933/2048) ≤ (1382234497/10000000000)) ∧ ((2476002673/2500000000) ≤ Real.sin (2933/2048) ∧ Real.sin (2933/2048) ≤ (9904010693/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 7 8 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 6 8 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1401688997/2500000000) ≤ Real.cos (527/128) ∧ Real.cos (527/128) ≤ (-5606755987/10000000000)) ∧ ((-4140177753/5000000000) ≤ Real.sin (527/128) ∧ Real.sin (527/128) ≤ (-1656071101/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (7/8) 7 8 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 6 8 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((2448848341/2500000000) ≤ Real.cos (415/2048) ∧ Real.cos (415/2048) ≤ (1959078673/2000000000)) ∧ ((2012527971/10000000000) ≤ Real.sin (415/2048) ∧ Real.sin (415/2048) ≤ (503131993/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (7/8) 7 8 (2453337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((9:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 9 (by norm_num) (3/4) 6 8 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((1169150393/10000000000) ≤ Real.cos (2977/2048) ∧ Real.cos (2977/2048) ≤ (584575197/5000000000)) ∧ ((9931419201/10000000000) ≤ Real.sin (2977/2048) ∧ Real.sin (2977/2048) ≤ (4965709601/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 9 16 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 8 16 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9736688167/10000000000) ≤ Real.cos (6905/2048) ∧ Real.cos (6905/2048) ≤ (-4868344083/5000000000)) ∧ ((-227967181/1000000000) ≤ Real.sin (6905/2048) ∧ Real.sin (6905/2048) ≤ (-2279671809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 9 16 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 8 16 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-75989199/78125000) ≤ Real.cos (2977/1024) ∧ Real.cos (2977/1024) ≤ (-9726617471/10000000000)) ∧ ((580566133/2500000000) ≤ Real.sin (2977/1024) ∧ Real.sin (2977/1024) ≤ (2322264533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 9 16 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 8 16 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((4196875093/10000000000) ≤ Real.cos (1165/1024) ∧ Real.cos (1165/1024) ≤ (2098437547/5000000000)) ∧ ((9076686589/10000000000) ≤ Real.sin (1165/1024) ∧ Real.sin (1165/1024) ≤ (907668659/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 9 16 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 8 16 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((562836179/5000000000) ≤ Real.cos (4941/1024) ∧ Real.cos (4941/1024) ≤ (1125672359/10000000000)) ∧ ((-9936441101/10000000000) ≤ Real.sin (4941/1024) ∧ Real.sin (4941/1024) ≤ (-99364411/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 9 16 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 8 16 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-446205223/5000000000) ≤ Real.cos (425/256) ∧ Real.cos (425/256) ≤ (-178482089/2000000000)) ∧ ((9960100581/10000000000) ≤ Real.sin (425/256) ∧ Real.sin (425/256) ≤ (4980050291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 9 16 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 8 16 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1721763061/5000000000) ≤ Real.cos (8931/2048) ∧ Real.cos (8931/2048) ≤ (-3443526121/10000000000)) ∧ ((-146693811/156250000) ≤ Real.sin (8931/2048) ∧ Real.sin (8931/2048) ≤ (-9388403903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 9 16 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 8 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((1792139677/2000000000) ≤ Real.cos (471/1024) ∧ Real.cos (471/1024) ≤ (4480349193/5000000000)) ∧ ((887826209/2000000000) ≤ Real.sin (471/1024) ∧ Real.sin (471/1024) ≤ (2219565523/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 9 16 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 8 16 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-8523760133/10000000000) ≤ Real.cos (5307/2048) ∧ Real.cos (5307/2048) ≤ (-2130940033/2500000000)) ∧ ((2614646879/5000000000) ≤ Real.sin (5307/2048) ∧ Real.sin (5307/2048) ≤ (5229293759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 9 16 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 8 16 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-1921436293/10000000000) ≤ Real.cos (9255/2048) ∧ Real.cos (9255/2048) ≤ (-480359073/2500000000)) ∧ ((-9813668151/10000000000) ≤ Real.sin (9255/2048) ∧ Real.sin (9255/2048) ≤ (-196273363/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 9 16 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 8 16 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((4999952111/5000000000) ≤ Real.cos (12859/2048) ∧ Real.cos (12859/2048) ≤ (9999904223/10000000000)) ∧ ((-8753399/2000000000) ≤ Real.sin (12859/2048) ∧ Real.sin (12859/2048) ≤ (-21883497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 9 16 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 8 16 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-109839049/2500000000) ≤ Real.cos (3307/2048) ∧ Real.cos (3307/2048) ≤ (-87871239/2000000000)) ∧ ((2497585911/2500000000) ≤ Real.sin (3307/2048) ∧ Real.sin (3307/2048) ≤ (1998068729/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 9 16 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 8 16 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-499806481/500000000) ≤ Real.cos (6377/2048) ∧ Real.cos (6377/2048) ≤ (-9996129619/10000000000)) ∧ ((278195327/10000000000) ≤ Real.sin (6377/2048) ∧ Real.sin (6377/2048) ≤ (2173401/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 9 16 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 8 16 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 10 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 9 16 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 10 16 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 9 16 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 10 16 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 9 16 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 10 16 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 9 16 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 10 16 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 9 16 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt100 : ((765806511/10000000000) ≤ Real.cos (765/512) ∧ Real.cos (765/512) ≤ (47862907/625000000)) ∧ ((99706339/100000000) ≤ Real.sin (765/512) ∧ Real.sin (765/512) ≤ (9970633901/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-2392410201/2500000000) ≤ Real.cos (7037/2048) ∧ Real.cos (7037/2048) ≤ (-9569640803/10000000000)) ∧ ((-90689497/312500000) ≤ Real.sin (7037/2048) ∧ Real.sin (7037/2048) ≤ (-2902063903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-4941354039/5000000000) ≤ Real.cos (765/256) ∧ Real.cos (765/256) ≤ (-9882708077/10000000000)) ∧ ((190889409/1250000000) ≤ Real.sin (765/256) ∧ Real.sin (765/256) ≤ (1527115273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((3324147129/10000000000) ≤ Real.cos (2523/2048) ∧ Real.cos (2523/2048) ≤ (332414713/1000000000)) ∧ ((2357833299/2500000000) ≤ Real.sin (2523/2048) ∧ Real.sin (2523/2048) ≤ (9431333197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((2160692349/10000000000) ≤ Real.cos (10097/2048) ∧ Real.cos (10097/2048) ≤ (43213847/200000000)) ∧ ((-1952756089/2000000000) ≤ Real.sin (10097/2048) ∧ Real.sin (10097/2048) ≤ (-2440945111/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((-2017354267/10000000000) ≤ Real.cos (3633/2048) ∧ Real.cos (3633/2048) ≤ (-1008677133/5000000000)) ∧ ((9794400531/10000000000) ≤ Real.sin (3633/2048) ∧ Real.sin (3633/2048) ≤ (2448600133/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((-568675103/2500000000) ≤ Real.cos (9181/2048) ∧ Real.cos (9181/2048) ≤ (-2274700411/10000000000)) ∧ ((-1217231349/1250000000) ≤ Real.sin (9181/2048) ∧ Real.sin (9181/2048) ≤ (-9737850791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((1663140797/2000000000) ≤ Real.cos (603/1024) ∧ Real.cos (603/1024) ≤ (4157851993/5000000000)) ∧ ((5554193661/10000000000) ≤ Real.sin (603/1024) ∧ Real.sin (603/1024) ≤ (2777096831/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-9149071699/10000000000) ≤ Real.cos (5583/2048) ∧ Real.cos (5583/2048) ≤ (-4574535849/5000000000)) ∧ ((4036643043/10000000000) ≤ Real.sin (5583/2048) ∧ Real.sin (5583/2048) ≤ (1009160761/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-106368377/2000000000) ≤ Real.cos (4771/1024) ∧ Real.cos (4771/1024) ≤ (-132960471/2500000000)) ∧ ((-2496461799/2500000000) ≤ Real.sin (4771/1024) ∧ Real.sin (4771/1024) ≤ (-1997169439/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((4950300159/5000000000) ≤ Real.cos (289/2048) ∧ Real.cos (289/2048) ≤ (9900600319/10000000000)) ∧ ((175806771/1250000000) ≤ Real.sin (289/2048) ∧ Real.sin (289/2048) ≤ (1406454169/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-96559693/500000000) ≤ Real.cos (3615/2048) ∧ Real.cos (3615/2048) ≤ (-1931193859/10000000000)) ∧ ((490587633/500000000) ≤ Real.sin (3615/2048) ∧ Real.sin (3615/2048) ≤ (9811752661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((492919691/10000000000) ≤ Real.cos (779/512) ∧ Real.cos (779/512) ≤ (123229923/2500000000)) ∧ ((249696103/250000000) ≤ Real.sin (779/512) ∧ Real.sin (779/512) ≤ (9987844121/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-1887229639/2000000000) ≤ Real.cos (7125/2048) ∧ Real.cos (7125/2048) ≤ (-4718074097/5000000000)) ∧ ((-1655227119/5000000000) ≤ Real.sin (7125/2048) ∧ Real.sin (7125/2048) ≤ (-3310454237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((-2487731017/2500000000) ≤ Real.cos (6231/2048) ∧ Real.cos (6231/2048) ≤ (-9950924067/10000000000)) ∧ ((123687497/1250000000) ≤ Real.sin (6231/2048) ∧ Real.sin (6231/2048) ≤ (989499977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((272858213/1000000000) ≤ Real.cos (2651/2048) ∧ Real.cos (2651/2048) ≤ (2728582131/10000000000)) ∧ ((9620542581/10000000000) ≤ Real.sin (2651/2048) ∧ Real.sin (2651/2048) ≤ (4810271291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((1418310927/5000000000) ≤ Real.cos (5) ∧ Real.cos (5) ≤ (567324371/2000000000)) ∧ ((-9589242747/10000000000) ≤ Real.sin (5) ∧ Real.sin (5) ≤ (-4794621373/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-2756841201/10000000000) ≤ Real.cos (3789/2048) ∧ Real.cos (3789/2048) ≤ (-6892103/25000000)) ∧ ((2403120713/2500000000) ≤ Real.sin (3789/2048) ∧ Real.sin (3789/2048) ≤ (9612482853/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-295759559/2000000000) ≤ Real.cos (9347/2048) ∧ Real.cos (9347/2048) ≤ (-739398897/5000000000)) ∧ ((-4945026721/5000000000) ≤ Real.sin (9347/2048) ∧ Real.sin (9347/2048) ≤ (-9890053441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((976036233/1250000000) ≤ Real.cos (691/1024) ∧ Real.cos (691/1024) ≤ (1561657973/2000000000)) ∧ ((6247448229/10000000000) ≤ Real.sin (691/1024) ∧ Real.sin (691/1024) ≤ (624744823/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((-473717539/500000000) ≤ Real.cos (5767/2048) ∧ Real.cos (5767/2048) ≤ (-9474350779/10000000000)) ∧ ((3199480787/10000000000) ≤ Real.sin (5767/2048) ∧ Real.sin (5767/2048) ≤ (799870197/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((405296029/10000000000) ≤ Real.cos (4867/1024) ∧ Real.cos (4867/1024) ≤ (40529603/1000000000)) ∧ ((-9991783381/10000000000) ≤ Real.sin (4867/1024) ∧ Real.sin (4867/1024) ≤ (-499589169/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((9717450913/10000000000) ≤ Real.cos (61/256) ∧ Real.cos (61/256) ≤ (4858725457/5000000000)) ∧ ((236032789/1000000000) ≤ Real.sin (61/256) ∧ Real.sin (61/256) ≤ (2360327891/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((-725505319/2500000000) ≤ Real.cos (955/512) ∧ Real.cos (955/512) ≤ (-116080851/400000000)) ∧ ((956965373/1000000000) ≤ Real.sin (955/512) ∧ Real.sin (955/512) ≤ (9569653731/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-9737800127/10000000000) ≤ Real.cos (863/256) ∧ Real.cos (863/256) ≤ (-4868900063/5000000000)) ∧ ((-142182331/625000000) ≤ Real.sin (863/256) ∧ Real.sin (863/256) ≤ (-454983459/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((314710963/5000000000) ≤ Real.cos (193/128) ∧ Real.cos (193/128) ≤ (629421927/10000000000)) ∧ ((9980171743/10000000000) ≤ Real.sin (193/128) ∧ Real.sin (193/128) ≤ (311880367/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-4752544043/5000000000) ≤ Real.cos (7081/2048) ∧ Real.cos (7081/2048) ≤ (-1901017617/2000000000)) ∧ ((-31069761/100000000) ≤ Real.sin (7081/2048) ∧ Real.sin (7081/2048) ≤ (-3106976099/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-1240095701/1250000000) ≤ Real.cos (193/64) ∧ Real.cos (193/64) ≤ (-9920765607/10000000000)) ∧ ((251269557/2000000000) ≤ Real.sin (193/64) ∧ Real.sin (193/64) ≤ (628173893/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((756960737/2500000000) ≤ Real.cos (2587/2048) ∧ Real.cos (2587/2048) ≤ (3027842949/10000000000)) ∧ ((9530591119/10000000000) ≤ Real.sin (2587/2048) ∧ Real.sin (2587/2048) ≤ (119132389/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((1251272211/5000000000) ≤ Real.cos (10169/2048) ∧ Real.cos (10169/2048) ≤ (2502544423/10000000000)) ∧ ((-4840900521/5000000000) ≤ Real.sin (10169/2048) ∧ Real.sin (10169/2048) ≤ (-9681801041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-238883007/1000000000) ≤ Real.cos (3711/2048) ∧ Real.cos (3711/2048) ≤ (-2388830069/10000000000)) ∧ ((2427620889/2500000000) ≤ Real.sin (3711/2048) ∧ Real.sin (3711/2048) ≤ (9710483557/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((-1878291407/10000000000) ≤ Real.cos (579/128) ∧ Real.cos (579/128) ≤ (-939145703/5000000000)) ∧ ((-1227752147/1250000000) ≤ Real.sin (579/128) ∧ Real.sin (579/128) ≤ (-392880687/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((8069445141/10000000000) ≤ Real.cos (647/1024) ∧ Real.cos (647/1024) ≤ (4034722571/5000000000)) ∧ ((2953136261/5000000000) ≤ Real.sin (647/1024) ∧ Real.sin (647/1024) ≤ (5906272523/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((-1864222909/2000000000) ≤ Real.cos (5675/2048) ∧ Real.cos (5675/2048) ≤ (-582569659/625000000)) ∧ ((1810857783/5000000000) ≤ Real.sin (5675/2048) ∧ Real.sin (5675/2048) ≤ (3621715567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((-31671253/5000000000) ≤ Real.cos (4819/1024) ∧ Real.cos (4819/1024) ≤ (-12668501/2000000000)) ∧ ((-1999959877/2000000000) ≤ Real.sin (4819/1024) ∧ Real.sin (4819/1024) ≤ (-1249974923/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((9820152993/10000000000) ≤ Real.cos (389/2048) ∧ Real.cos (389/2048) ≤ (4910076497/5000000000)) ∧ ((1888013553/10000000000) ≤ Real.sin (389/2048) ∧ Real.sin (389/2048) ≤ (944006777/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-120863423/500000000) ≤ Real.cos (3717/2048) ∧ Real.cos (3717/2048) ≤ (-2417268459/10000000000)) ∧ ((1212930421/1250000000) ≤ Real.sin (3717/2048) ∧ Real.sin (3717/2048) ≤ (9703443369/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp137 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 10 16 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 9 16 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (159/8) ≤ t) (h4 : t ≤ (641/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (159/8) ≤ t ∧ t ≤ (641/32) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (55105200854441613/4000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (222153671369747297/16000000000000000) := imul_nn (55105200854441613/4000000000000000) (222153671369747297/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1268701/1048576) (1382435/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2589/2048) (56867/1048576) (by norm_num) hx2
  have hc2r : (499413289/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3535563113/10000000000) := cos_encl2 _ (2589/2048) (isub (499413289/2000000000) (3535563113/10000000000) (imul_nn (3014095269/10000000000) (3018534289/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-64628603/1250000000) (64628603/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2338955147/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9697246407/10000000000) := sin_encl2 _ (2589/2048) (iadd (2338955147/2500000000) (9697246407/10000000000) (imul_nn (9519523543/10000000000) (2383385863/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-32740591/2000000000) (32740591/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (499413289/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3535563113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2338955147/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9697246407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (312133231/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (963889951/5000000000) := imul_nn (312133231/2500000000) (963889951/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2338954589/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1321865579/2500000000) := imul_nn (2338954589/5000000000) (1321865579/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (2812133231/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5963889951/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2338954589/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1321865579/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (87339676949040651/4000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (704210477036828359/32000000000000000) := imul_nn (87339676949040651/4000000000000000) (704210477036828359/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1565189/524288) (1655291/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (3145/1024) (45051/524288) (by norm_num) hx3
  have hc3r : (-1254457237/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-154345463/156250000) := cos_encl2 _ (3145/1024) (isub (-1254457237/1250000000) (-154345463/156250000) (imul_py (-9975297203/10000000000) (-397538813/400000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-60360693/10000000000) (60360693/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-157293391/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (155961389/1000000000) := sin_encl2 _ (3145/1024) (iadd (-157293391/10000000000) (155961389/1000000000) (imul_nn (699863581/10000000000) (351228459/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-214289243/2500000000) (214289243/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1254457237/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-154345463/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-157293391/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (155961389/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3837646109/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-823175459/2500000000) := imul_px (-3837646109/10000000000) (-823175459/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-30074579/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (149099497/2500000000) := imul_px (-30074579/5000000000) (149099497/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (1482177363/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4317539033/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (230888001/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (367741269/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (110210401708957161/4000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (44430734273920999/1600000000000000) := imul_nn (110210401708957161/4000000000000000) (44430734273920999/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2537403/1048576) (2764869/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (2589/1024) (113733/1048576) (by norm_num) hx4
  have hc4r : (-4400976177/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7505324761/10000000000) := cos_encl2 _ (2589/1024) (isub (-4400976177/5000000000) (-7505324761/10000000000) (imul_py (-163553803/200000000) (-1625917393/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-156065551/2500000000) (156065551/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (241731177/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6642452517/10000000000) := sin_encl2 _ (2589/1024) (iadd (241731177/500000000) (6642452517/10000000000) (imul_nn (22350041/39062500) (5755465561/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-221746739/2500000000) (221746739/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4400976177/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-7505324761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (241731177/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (6642452517/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1308418791/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-375266059/2000000000) := imul_px (-1308418791/5000000000) (-375266059/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (302163827/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (987407037/5000000000) := imul_nn (302163827/2500000000) (987407037/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (4794049233/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6758747771/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (182075479/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3929337189/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (255900628076873553/8000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (103164970187082859/3200000000000000) := imul_nn (255900628076873553/8000000000000000) (103164970187082859/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (299577/524288) (431559/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (357/512) (65991/524288) (by norm_num) hx5
  have hc5r : (6797055867/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8474236113/10000000000) := cos_encl2 _ (357/512) (isub (6797055867/10000000000) (8474236113/10000000000) (imul_nn (3802641697/5000000000) (3833004293/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-808227527/10000000000) (808227527/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (5405470263/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1846535783/2500000000) := sin_encl2 _ (357/512) (iadd (5405470263/10000000000) (1846535783/2500000000) (imul_nn (6370374233/10000000000) (3210619581/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-96490397/1000000000) (96490397/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (6797055867/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (8474236113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (5405470263/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1846535783/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (679705141/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (518133997/2500000000) := imul_nn (679705141/5000000000) (518133997/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (1081093343/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1806422107/10000000000) := imul_nn (1081093343/10000000000) (1806422107/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1230691903/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8831283759/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6907508671/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1933019297/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (284889755607112239/8000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (229703563955150749/6400000000000000) := imul_nn (284889755607112239/8000000000000000) (229703563955150749/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (4399079/1048576) (4693017/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (8879/2048) (146969/1048576) (by norm_num) hx6
  have hc6r : (-4983974451/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2341407273/10000000000) := cos_encl2 _ (8879/2048) (isub (-4983974451/10000000000) (-2341407273/10000000000) (imul_py (-3680768019/10000000000) (-728922741/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-40725201/312500000) (40725201/312500000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4906926207/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-108634079/125000000) := sin_encl2 _ (8879/2048) (iadd (-4906926207/5000000000) (-108634079/125000000) (imul_py (-581122119/625000000) (-920662483/1000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-51589851/1000000000) (51589851/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-4983974451/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2341407273/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4906926207/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-108634079/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1039187033/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-390234173/10000000000) := imul_px (-1039187033/10000000000) (-390234173/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2046244071/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-289690601/2000000000) := imul_px (-2046244071/10000000000) (-289690601/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2557136241/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4220524793/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (24306323/50000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (205416087/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-1055131199/10000000000) (0) hM hS6 (by norm_num)
  have e2 := imul_nn (3864705357/400000000) (164589639709/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-3117561099/5000000000) (-1170702519/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (5582961283/625000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (162248234671/10000000000) := iadd (5582961283/625000000) (162248234671/10000000000) (iadd (47781251363/5000000000) (164589639709/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (101646165579/10000000000) (4227119363/250000000) hT hS6 (by norm_num)
  have f2 := imul_py (-205416087/2000000000) (0) hM hI6 (by norm_num)
  have f3 := icmul (-6138732213/5000000000) (-869071803/1000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (110336883609/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (182389319381/10000000000) := isub (110336883609/10000000000) (182389319381/10000000000) (isub (101646165579/10000000000) (34022370991/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (6494919/500000000) hM hr6 (by norm_num)
  have u2 := imul_px (-10247206637/2500000000) (-14394001737/5000000000) hT hi6 (by norm_num)
  have hY := iadd (-10247206637/2500000000) (-14329052547/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4163243051/2000000000) (-1938976047/2500000000) hT hr6 (by norm_num)
  have v2 := imul_nx (0) (255780509/10000000000) hM hi6 (by norm_num)
  have hYI := isub (-5267998941/2500000000) (-1938976047/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-411009/1024) (-25281/64) hm hsq (by norm_num)
  have hwi := imul_nn (477/32) (641/32) hT h2s (by norm_num)
  have g1 := imul_nx (154148595743/10000000000) (208552355101/5000000000) hw hr6 (by norm_num)
  have g2 := imul_px (-10247206637/2500000000) (-4318200521/2000000000) hwi hi6 (by norm_num)
  have hZ := iadd (22631953839/2000000000) (395513707597/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4163243051/2000000000) (-5816928141/10000000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (572161569053/10000000000) (821313212283/10000000000) hw hi6 (by norm_num)
  have hZI := isub (-421064713769/5000000000) (-288989248597/5000000000) g3 g4 (by norm_num)
  have hPR2 : (13153512067/1250000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (47058973471/2500000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (102518593653/10000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (23112229767/1250000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13153512067/1250000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (102518593653/10000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (7/8) (1) (641/32) (3498145/16777216) (13153512067/1250000000) (102518593653/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (641/32) ≤ t) (h4 : t ≤ (323/16)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (641/32) ≤ t ∧ t ≤ (323/16) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2r : (222153671369163987/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (111943269660574691/8000000000000000) := imul_nn (222153671369163987/16000000000000000) (111943269660574691/8000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (691133/524288) (748099/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2811/2048) (28483/524288) (by norm_num) hx2
  have hc2r : (143388229/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2502049099/10000000000) := cos_encl2 _ (2811/2048) (isub (143388229/1000000000) (2502049099/10000000000) (imul_nn (983256273/5000000000) (1969418843/10000000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-33289391/625000000) (33289391/625000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9682690897/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9911144283/10000000000) := sin_encl2 _ (2811/2048) (iadd (9682690897/10000000000) (9911144283/10000000000) (imul_nn (9789683537/10000000000) (9804151643/10000000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-20897/1953125) (20897/1953125) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (143388229/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2502049099/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9682690897/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9911144283/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (156365923/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (92982981/625000000) := imul_nn (156365923/2000000000) (92982981/625000000) hp2 hc2 (by norm_num)
  have hi2 : (263976149/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2946601617/5000000000) := imul_nn (263976149/500000000) (2946601617/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2156365923/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (717982981/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (263976149/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2946601617/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp19 rp20 h1 h2
  have hx3r : (352105238517830549/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (354851769240086677/16000000000000000) := imul_nn (352105238517830549/16000000000000000) (354851769240086677/16000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1655003/524288) (1745189/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (6641/2048) (45093/524288) (by norm_num) hx3
  have hc3r : (-2508936541/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912682341/5000000000) := cos_encl2 _ (6641/2048) (isub (-2508936541/2500000000) (-4912682341/5000000000) (imul_py (-4974477247/5000000000) (-154877443/156250000) pt18.1 hd3.1 (by norm_num)) (imul_nx (-8679167/1000000000) (8679167/1000000000) pt18.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1864801139/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-149687957/10000000000) := sin_encl2 _ (6641/2048) (iadd (-1864801139/10000000000) (-149687957/10000000000) (imul_py (-201822149/2000000000) (-1005378351/10000000000) pt18.2 hd3.1 (by norm_num)) (imul_nx (-427845197/5000000000) (427845197/5000000000) pt18.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2508936541/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4912682341/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1864801139/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-149687957/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4402596507/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1878613417/5000000000) := imul_px (-4402596507/10000000000) (-1878613417/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-818072403/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-57240787/10000000000) := imul_px (-818072403/10000000000) (-57240787/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1594808277/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3865250431/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4461450577/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5835962447/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp22 rp23 h1 h2
  have hx4r : (444307342738626039/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (22388653932100597/800000000000000) := imul_nn (444307342738626039/16000000000000000) (22388653932100597/800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2764231/1048576) (2991673/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (5621/2048) (113721/1048576) (by norm_num) hx4
  have hc4r : (-2410422843/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4374427043/5000000000) := cos_encl2 _ (5621/2048) (isub (-2410422843/2500000000) (-4374427043/5000000000) (imul_py (-1152798899/1250000000) (-4584077133/5000000000) pt21.1 hd4.1 (by norm_num)) (imul_px (-20965009/500000000) (20965009/500000000) pt21.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1421634259/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2433196949/5000000000) := sin_encl2 _ (5621/2048) (iadd (1421634259/5000000000) (2433196949/5000000000) (imul_nn (1921731319/5000000000) (1933099889/5000000000) pt21.2 hd4.1 (by norm_num)) (imul_nx (-25004853/250000000) (25004853/250000000) pt21.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2410422843/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4374427043/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1421634259/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2433196949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-681770811/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-520209751/2000000000) := imul_px (-681770811/2000000000) (-520209751/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (845308421/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1720530759/10000000000) := imul_nn (845308421/10000000000) (1720530759/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2970379053/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5129452107/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2653379499/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3778246603/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp25 rp26 h1 h2
  have hx5r : (1031649701869660047/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (51984844571650177/1600000000000000) := imul_nn (1031649701869660047/32000000000000000) (51984844571650177/1600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (862823/1048576) (1126809/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1943/2048) (131993/1048576) (by norm_num) hx5
  have hc5r : (237900131/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (856267033/1250000000) := cos_encl2 _ (1943/2048) (isub (237900131/500000000) (856267033/1250000000) (imul_nn (1156197223/2000000000) (5827152769/10000000000) pt24.1 hd5.1 (by norm_num)) (imul_px (-204596699/2000000000) (204596699/2000000000) pt24.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (3664432917/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (886027613/1000000000) := sin_encl2 _ (1943/2048) (iadd (3664432917/5000000000) (886027613/1000000000) (imul_nn (8062378117/10000000000) (8126763847/10000000000) pt24.2 hd5.1 (by norm_num)) (imul_px (-733512283/10000000000) (733512283/10000000000) pt24.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (237900131/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (856267033/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (3664432917/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (886027613/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (46546353/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2048669441/10000000000) := imul_nn (46546353/400000000) (2048669441/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1792411667/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (662460433/2500000000) := imul_nn (1792411667/10000000000) (662460433/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (2067018939/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1794530387/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1419834133/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (5103167469/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp28 rp29 h1 h2
  have hx6r : (1148517819774584561/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (115747661712189847/3200000000000000) := imul_nn (1148517819774584561/32000000000000000) (115747661712189847/3200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (4692633/1048576) (4986215/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2363/512) (146791/1048576) (by norm_num) hx6
  have hc6r : (-147707797/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (432792947/10000000000) := cos_encl2 _ (2363/512) (isub (-147707797/625000000) (432792947/10000000000) (imul_py (-970018369/10000000000) (-240128359/2500000000) pt27.1 hd6.1 (by norm_num)) (imul_nx (-1393306383/10000000000) (1393306383/10000000000) pt27.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-10088635679/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9719523327/10000000000) := sin_encl2 _ (2363/512) (iadd (-10088635679/10000000000) (-9719523327/10000000000) (imul_py (-398113681/400000000) (-9855316981/10000000000) pt27.2 hd6.1 (by norm_num)) (imul_nx (-67896827/5000000000) (67896827/5000000000) pt27.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-147707797/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (432792947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-10088635679/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9719523327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-154116879/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (28223247/2500000000) := imul_px (-154116879/2500000000) (28223247/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-2631596087/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1013286511/5000000000) := imul_px (-2631596087/10000000000) (-1013286511/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1758785181/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (911376817/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2233787289/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2044940479/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp31 rp32 h1 h2
  have hx7r : (1247328405543856939/32000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (157132244536288473/4000000000000000) := imul_nn (1247328405543856939/32000000000000000) (157132244536288473/4000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (335517/262144) (415331/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (2933/2048) (39907/262144) (by norm_num) hx7
  have hc7r : (-7075029/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2889952983/10000000000) := cos_encl2 _ (2933/2048) (isub (-7075029/500000000) (2889952983/10000000000) (imul_nn (683108953/5000000000) (1382234497/10000000000) pt30.1 hd7.1 (by norm_num)) (imul_px (-753859243/5000000000) (753859243/5000000000) pt30.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2394706617/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10114432569/10000000000) := sin_encl2 _ (2933/2048) (iadd (2394706617/2500000000) (10114432569/10000000000) (imul_nn (1223656043/1250000000) (9904010693/10000000000) pt30.2 hd7.1 (by norm_num)) (imul_px (-52605469/2500000000) (52605469/2500000000) pt30.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-7075029/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2889952983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2394706617/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (10114432569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-411003/125000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (335766631/5000000000) := imul_px (-411003/125000000) (335766631/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1745224069/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1175136401/5000000000) := imul_nn (1745224069/10000000000) (1175136401/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1742345061/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3981273899/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6212798647/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5265017359/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp34 rp35 h1 h2
  have hx8r : (1332922028216175541/32000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (671659617962874821/16000000000000000) := imul_nn (1332922028216175541/32000000000000000) (671659617962874821/16000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (259175/65536) (280473/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (527/128) (10649/65536) (by norm_num) hx8
  have hc8r : (-6952237949/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2093627833/5000000000) := cos_encl2 _ (527/128) (isub (-6952237949/10000000000) (-2093627833/5000000000) (imul_py (-1401688997/2500000000) (-5532737627/10000000000) pt33.1 hd8.1 (by norm_num)) (imul_nx (-1345481961/10000000000) (1345481961/10000000000) pt33.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-9191402023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7259994737/10000000000) := sin_encl2 _ (527/128) (iadd (-9191402023/10000000000) (-7259994737/10000000000) (imul_py (-4140177753/5000000000) (-4085520627/5000000000) pt33.2 hd8.1 (by norm_num)) (imul_nx (-911046517/10000000000) (911046517/10000000000) pt33.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6952237949/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2093627833/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-9191402023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7259994737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-730764577/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-678774181/10000000000) := imul_px (-730764577/5000000000) (-678774181/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1932255789/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1176879889/10000000000) := imul_px (-1932255789/10000000000) (-1176879889/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (252895121/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7283773617/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2140271429/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (9353154829/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp37 rp38 h1 h2
  have hx9r : (352105238517979261/8000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (709703538479886853/16000000000000000) := imul_nn (352105238517979261/8000000000000000) (709703538479886853/16000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (32351/1048576) (392609/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (415/2048) (180129/1048576) (by norm_num) hx9
  have hc9r : (9305142007/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5070557139/5000000000) := cos_encl2 _ (415/2048) (isub (9305142007/10000000000) (5070557139/5000000000) (imul_nn (241271573/250000000) (1959078673/2000000000) pt36.1 hd9.1 (by norm_num)) (imul_px (-345720913/10000000000) (345720913/10000000000) pt36.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (300137459/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1847611877/5000000000) := sin_encl2 _ (415/2048) (iadd (300137459/10000000000) (1847611877/5000000000) (imul_nn (1982833241/10000000000) (503131993/2500000000) pt36.2 hd9.1 (by norm_num)) (imul_px (-841347891/5000000000) (841347891/5000000000) pt36.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (9305142007/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5070557139/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (300137459/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1847611877/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (340173381/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1951659729/10000000000) := imul_nn (340173381/2500000000) (1951659729/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1371537/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (142229329/2000000000) := imul_nn (1371537/312500000) (142229329/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (845963623/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4617716673/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2162216021/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (5032150737/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-2308858337/10000000000) (-422981811/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (86623779341/10000000000) (203173086007/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (3061560429/2500000000) (17564937561/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (603507267/62500000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (220315041757/10000000000) := iadd (603507267/62500000) (220315041757/10000000000) (iadd (21078730251/2500000000) (50687526049/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16945708823/2500000000) (186440310673/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-2516075369/10000000000) (-108110801/2000000000) hM hI9 (by norm_num)
  have f3 := icmul (12343833/312500000) (1280063961/2000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (15480767373/2500000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (94280691693/5000000000) := isub (15480767373/2500000000) (94280691693/5000000000) (isub (68323389297/10000000000) (94478193021/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-487914933/10000000000) (-17008669/1000000000) hM hr9 (by norm_num)
  have u2 := imul_nn (879155217/10000000000) (56079191/39062500) hT hi9 (by norm_num)
  have hY := iadd (97810071/2500000000) (7093093103/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3407049019/1250000000) (1969956539/500000000) hT hr9 (by norm_num)
  have v2 := imul_py (-88893331/5000000000) (-1371537/2500000000) hM hi9 (by norm_num)
  have hYI := isub (272618783/100000000) (19788458721/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-7/32) (-3/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-104385/256) (-410977/1024) hm hsq (by norm_num)
  have hwi := imul_nn (641/64) (969/64) hT h2s (by norm_num)
  have g1 := imul_py (-795796878171/10000000000) (-21844286813/400000000) hw hr9 (by norm_num)
  have g2 := imul_nn (54947201/1250000000) (168237573/156250000) hwi hi9 (by norm_num)
  have hZ := iadd (-795357300563/10000000000) (-535339965653/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3407049019/2500000000) (5909869617/2000000000) hwi hr9 (by norm_num)
  have g4 := imul_py (-18123301401/625000000) (-17614692551/10000000000) hw hi9 (by norm_num)
  have hZI := isub (31242888627/10000000000) (319522170501/10000000000) g3 g4 (by norm_num)
  have hPR2 : (82103650167/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (107581285041/5000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5302987097/1250000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (44472245713/2500000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (82103650167/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5302987097/1250000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (3/4) (7/8) (323/16) (3228779/16777216) (82103650167/10000000000) (5302987097/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (641/32) ≤ t) (h4 : t ≤ (323/16)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (641/32) ≤ t ∧ t ≤ (323/16) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (222153671369163987/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (111943269660574691/8000000000000000) := imul_nn (222153671369163987/16000000000000000) (111943269660574691/8000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (691133/524288) (748099/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2811/2048) (28483/524288) (by norm_num) hx2
  have hc2r : (143388229/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2502049099/10000000000) := cos_encl2 _ (2811/2048) (isub (143388229/1000000000) (2502049099/10000000000) (imul_nn (983256273/5000000000) (1969418843/10000000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-33289391/625000000) (33289391/625000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9682690897/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9911144283/10000000000) := sin_encl2 _ (2811/2048) (iadd (9682690897/10000000000) (9911144283/10000000000) (imul_nn (9789683537/10000000000) (9804151643/10000000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-20897/1953125) (20897/1953125) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (143388229/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2502049099/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9682690897/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9911144283/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (358470487/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (68212613/500000000) := imul_nn (358470487/5000000000) (68212613/500000000) hp2 hc2 (by norm_num)
  have hi2 : (2420672147/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5404090987/10000000000) := imul_nn (2420672147/5000000000) (5404090987/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (5358470487/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (568212613/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2420672147/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5404090987/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (352105238517830549/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (354851769240086677/16000000000000000) := imul_nn (352105238517830549/16000000000000000) (354851769240086677/16000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1655003/524288) (1745189/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (6641/2048) (45093/524288) (by norm_num) hx3
  have hc3r : (-2508936541/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912682341/5000000000) := cos_encl2 _ (6641/2048) (isub (-2508936541/2500000000) (-4912682341/5000000000) (imul_py (-4974477247/5000000000) (-154877443/156250000) pt18.1 hd3.1 (by norm_num)) (imul_nx (-8679167/1000000000) (8679167/1000000000) pt18.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1864801139/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-149687957/10000000000) := sin_encl2 _ (6641/2048) (iadd (-1864801139/10000000000) (-149687957/10000000000) (imul_py (-201822149/2000000000) (-1005378351/10000000000) pt18.2 hd3.1 (by norm_num)) (imul_nx (-427845197/5000000000) (427845197/5000000000) pt18.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2508936541/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4912682341/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1864801139/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-149687957/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1918839931/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1637560097/5000000000) := imul_px (-1918839931/5000000000) (-1637560097/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-89137739/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-12473991/2500000000) := imul_px (-89137739/1250000000) (-12473991/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (859907639/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4044566033/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2064121191/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5354195023/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (444307342738626039/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (22388653932100597/800000000000000) := imul_nn (444307342738626039/16000000000000000) (22388653932100597/800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2764231/1048576) (2991673/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (5621/2048) (113721/1048576) (by norm_num) hx4
  have hc4r : (-2410422843/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4374427043/5000000000) := cos_encl2 _ (5621/2048) (isub (-2410422843/2500000000) (-4374427043/5000000000) (imul_py (-1152798899/1250000000) (-4584077133/5000000000) pt21.1 hd4.1 (by norm_num)) (imul_px (-20965009/500000000) (20965009/500000000) pt21.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1421634259/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2433196949/5000000000) := sin_encl2 _ (5621/2048) (iadd (1421634259/5000000000) (2433196949/5000000000) (imul_nn (1921731319/5000000000) (1933099889/5000000000) pt21.2 hd4.1 (by norm_num)) (imul_nx (-25004853/250000000) (25004853/250000000) pt21.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2410422843/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4374427043/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1421634259/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2433196949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-716623407/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1093606239/5000000000) := imul_px (-716623407/2500000000) (-1093606239/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (71081679/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (723394193/5000000000) := imul_nn (71081679/1000000000) (723394193/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1003191871/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1475479897/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1209764793/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6800983409/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (1031649701869660047/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (51984844571650177/1600000000000000) := imul_nn (1031649701869660047/32000000000000000) (51984844571650177/1600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (862823/1048576) (1126809/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1943/2048) (131993/1048576) (by norm_num) hx5
  have hc5r : (237900131/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (856267033/1250000000) := cos_encl2 _ (1943/2048) (isub (237900131/500000000) (856267033/1250000000) (imul_nn (1156197223/2000000000) (5827152769/10000000000) pt24.1 hd5.1 (by norm_num)) (imul_px (-204596699/2000000000) (204596699/2000000000) pt24.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (3664432917/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (886027613/1000000000) := sin_encl2 _ (1943/2048) (iadd (3664432917/5000000000) (886027613/1000000000) (imul_nn (8062378117/10000000000) (8126763847/10000000000) pt24.2 hd5.1 (by norm_num)) (imul_px (-733512283/10000000000) (733512283/10000000000) pt24.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (237900131/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (856267033/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (3664432917/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (886027613/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (9515999/100000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1675331409/10000000000) := imul_nn (9515999/100000000) (1675331409/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (293154441/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2166949433/10000000000) := imul_nn (293154441/2000000000) (2166949433/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (620545923/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7577250997/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6304831377/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4483966421/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (1148517819774584561/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (115747661712189847/3200000000000000) := imul_nn (1148517819774584561/32000000000000000) (115747661712189847/3200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (4692633/1048576) (4986215/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2363/512) (146791/1048576) (by norm_num) hx6
  have hc6r : (-147707797/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (432792947/10000000000) := cos_encl2 _ (2363/512) (isub (-147707797/625000000) (432792947/10000000000) (imul_py (-970018369/10000000000) (-240128359/2500000000) pt27.1 hd6.1 (by norm_num)) (imul_nx (-1393306383/10000000000) (1393306383/10000000000) pt27.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-10088635679/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9719523327/10000000000) := sin_encl2 _ (2363/512) (iadd (-10088635679/10000000000) (-9719523327/10000000000) (imul_py (-398113681/400000000) (-9855316981/10000000000) pt27.2 hd6.1 (by norm_num)) (imul_nx (-67896827/5000000000) (67896827/5000000000) pt27.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-147707797/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (432792947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-10088635679/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9719523327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-492766659/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (90239793/10000000000) := imul_px (-492766659/10000000000) (90239793/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-420707589/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1619919009/10000000000) := imul_px (-420707589/2000000000) (-1619919009/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (178864029/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (766749079/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (525161679/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (7348013833/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-958436349/10000000000) (0) hM hS6 (by norm_num)
  have e2 := imul_nn (84157159059/10000000000) (74169014627/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (-1478299977/5000000000) (270719379/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (20060530689/2500000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (37219867003/2500000000) := iadd (20060530689/2500000000) (37219867003/2500000000) (iadd (8319872271/1000000000) (74169014627/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (44785876011/5000000000) (38696867581/2500000000) hT hS6 (by norm_num)
  have f2 := imul_py (-91850173/1000000000) (0) hM hI6 (by norm_num)
  have f3 := icmul (-1262122767/1000000000) (-4859757027/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (24822816519/2500000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (42081799931/2500000000) := isub (24822816519/2500000000) (42081799931/2500000000) (isub (44785876011/5000000000) (77852986027/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-451199/400000000) (61595833/10000000000) hM hr6 (by norm_num)
  have u2 := imul_px (-8493034453/2000000000) (-32449002649/10000000000) hT hi6 (by norm_num)
  have hY := iadd (-530955653/125000000) (-1012106463/312500000) u1 u2 (by norm_num)
  have v1 := imul_px (-9947726929/10000000000) (910857911/5000000000) hT hr6 (by norm_num)
  have v2 := imul_nx (0) (65735561/2500000000) hM hi6 (by norm_num)
  have hYI := isub (-10210669173/10000000000) (910857911/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-104361/256) (-410881/1024) hm hsq (by norm_num)
  have hwi := imul_nn (1923/128) (323/16) hT h2s (by norm_num)
  have g1 := imul_nx (-7357433623/2000000000) (200881333203/10000000000) hw hr6 (by norm_num)
  have g2 := imul_px (-8493034453/2000000000) (-12168375993/5000000000) hwi hi6 (by norm_num)
  have hZ := iadd (-3962617019/500000000) (176544581217/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-9947726929/10000000000) (910857911/5000000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (649994084313/10000000000) (857528607337/10000000000) hw hi6 (by norm_num)
  have hZI := isub (-433738167133/5000000000) (-648172368491/10000000000) g3 g4 (by norm_num)
  have hPR2 : (47667549607/5000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (34513940441/2000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5395757859/625000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (32886028061/2000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (47667549607/5000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5395757859/625000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (7/8) (1) (323/16) (3498145/16777216) (47667549607/5000000000) (5395757859/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (323/16) ≤ t) (h4 : t ≤ (1297/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (323/16) ≤ t ∧ t ≤ (1297/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (111943269660280761/8000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (449505946593700849/32000000000000000) := imul_nn (111943269660280761/8000000000000000) (449505946593700849/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1495829/1048576) (1552619/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2977/2048) (28395/1048576) (by norm_num) hx2
  have hc2r : (449891519/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1438089077/10000000000) := cos_encl2 _ (2977/2048) (isub (449891519/5000000000) (1438089077/10000000000) (imul_nn (1168721721/10000000000) (584575197/5000000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-268938683/10000000000) (268938683/10000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4948058861/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9963079307/10000000000) := sin_encl2 _ (2977/2048) (iadd (4948058861/5000000000) (9963079307/10000000000) (imul_nn (9927777827/10000000000) (4965709601/5000000000) pt39.2 hd2.1 (by norm_num)) (imul_px (-6332021/2000000000) (6332021/2000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (449891519/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1438089077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4948058861/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9963079307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (76158491/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1016882779/10000000000) := imul_nn (76158491/1250000000) (1016882779/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (6700934439/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (7044962601/10000000000) := imul_nn (6700934439/10000000000) (7044962601/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1326158491/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (11016882779/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (6700934439/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (7044962601/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (177425884619749247/8000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1424900138403691703/64000000000000000) := imul_nn (177425884619749247/8000000000000000) (1424900138403691703/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3490343/1048576) (3580377/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (6905/2048) (45017/1048576) (by norm_num) hx3
  have hc3r : (-9834558027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-962984537/1000000000) := cos_encl2 _ (6905/2048) (isub (-9834558027/10000000000) (-962984537/1000000000) (imul_py (-9736688167/10000000000) (-972771523/1000000000) pt42.1 hd3.1 (by norm_num)) (imul_nx (-4893493/500000000) (4893493/500000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2697682991/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-74382391/400000000) := sin_encl2 _ (6905/2048) (iadd (-2697682991/10000000000) (-74382391/400000000) (imul_py (-227967181/1000000000) (-569392739/2500000000) pt42.2 hd3.1 (by norm_num)) (imul_nx (-418011181/10000000000) (418011181/10000000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9834558027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-962984537/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2697682991/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-74382391/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5677986381/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1297712579/2500000000) := imul_px (-5677986381/10000000000) (-1297712579/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-194688557/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1002372943/10000000000) := imul_px (-194688557/1250000000) (-1002372943/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4931281547/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5826032463/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5143425983/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3021294829/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (223886539320711717/8000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (89901189318682583/3200000000000000) := imul_nn (223886539320711717/8000000000000000) (89901189318682583/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1495829/524288) (1552619/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2977/1024) (28395/524288) (by norm_num) hx4
  have hc4r : (-9852389379/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9586580433/10000000000) := cos_encl2 _ (2977/1024) (isub (-9852389379/10000000000) (-9586580433/10000000000) (imul_py (-75989199/78125000) (-485617617/500000000) pt45.1 hd4.1 (by norm_num)) (imul_px (-125771907/10000000000) (125771907/10000000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (358414641/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2849050009/10000000000) := sin_encl2 _ (2977/1024) (iadd (358414641/2000000000) (2849050009/10000000000) (imul_nn (2318858681/10000000000) (2322264533/10000000000) pt45.2 hd4.1 (by norm_num)) (imul_nx (-131696369/2500000000) (131696369/2500000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-9852389379/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9586580433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (358414641/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2849050009/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-615774483/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-4395465107/10000000000) := imul_px (-615774483/1250000000) (-4395465107/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (32866757/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (284905069/2000000000) := imul_nn (32866757/400000000) (284905069/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (5085683/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (357641839/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1491273727/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7467115003/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (519848445715912941/16000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (208744097242818203/6400000000000000) := imul_nn (519848445715912941/16000000000000000) (208744097242818203/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1126797/1048576) (1259123/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1165/1024) (66163/1048576) (by norm_num) hx5
  have hc5r : (1807900061/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2384797723/5000000000) := cos_encl2 _ (1165/1024) (isub (1807900061/5000000000) (2384797723/5000000000) (imul_nn (2094260237/5000000000) (2098437547/5000000000) pt48.1 hd5.1 (by norm_num)) (imul_px (-17897511/312500000) (17897511/312500000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (274806363/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9341500821/10000000000) := sin_encl2 _ (1165/1024) (iadd (274806363/312500000) (9341500821/10000000000) (imul_nn (9058617847/10000000000) (907668659/1000000000) pt48.2 hd5.1 (by norm_num)) (imul_px (-264814231/10000000000) (264814231/10000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1807900061/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2384797723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (274806363/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9341500821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1462290313/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (533257189/2500000000) := imul_nn (1462290313/10000000000) (533257189/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (1778180957/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (417764779/1000000000) := imul_nn (1778180957/5000000000) (417764779/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (366843999/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (222724757/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4760728411/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (11644762793/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (578738308560360083/16000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (464782406317988333/12800000000000000) := imul_nn (578738308560360083/16000000000000000) (464782406317988333/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (4986173/1048576) (5132995/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (4941/1024) (73411/1048576) (by norm_num) hx6
  have hc6r : (17090463/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (910662221/5000000000) := cos_encl2 _ (4941/1024) (isub (17090463/400000000) (910662221/5000000000) (imul_nn (561456829/5000000000) (1125672359/10000000000) pt51.1 hd6.1 (by norm_num)) (imul_nx (-695652083/10000000000) (695652083/10000000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-312976551/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9833281203/10000000000) := sin_encl2 _ (4941/1024) (iadd (-312976551/312500000) (-9833281203/10000000000) (imul_py (-9936441101/10000000000) (-4956044867/5000000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-78808531/10000000000) (78808531/10000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (17090463/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (910662221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-312976551/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9833281203/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (77974679/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (148710567/2000000000) := imul_nn (77974679/5000000000) (148710567/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1022177471/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-448640243/1250000000) := imul_px (-1022177471/2500000000) (-448640243/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (811662677/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4307148947/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2716373469/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (8055640849/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (628528978144564417/16000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (630961365831474147/16000000000000000) := imul_nn (628528978144564417/16000000000000000) (630961365831474147/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (830443/524288) (910357/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (425/256) (39957/524288) (by norm_num) hx7
  have hc7r : (-51609029/312500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-130740287/10000000000) := cos_encl2 _ (425/256) (isub (-51609029/312500000) (-130740287/10000000000) (imul_py (-446205223/5000000000) (-889818769/10000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-379539241/5000000000) (379539241/5000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9863162841/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1253514113/1250000000) := sin_encl2 _ (425/256) (iadd (9863162841/10000000000) (1253514113/1250000000) (imul_nn (9931175163/10000000000) (4980050291/5000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-34006161/5000000000) (34006161/5000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-51609029/312500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-130740287/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9863162841/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1253514113/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-624204379/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-43756403/10000000000) := imul_px (-624204379/10000000000) (-43756403/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3301021769/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1895135921/5000000000) := imul_nn (3301021769/10000000000) (1895135921/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (39964839/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (133231017/312500000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (8733768707/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (11845912691/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp58 rp59 h1 h2
  have hx8r : (671659617962285023/16000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2697035679559902919/64000000000000000) := imul_nn (671659617962285023/16000000000000000) (2697035679559902919/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (4487487/1048576) (4657857/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8931/2048) (85185/1048576) (by norm_num) hx8
  have hc8r : (-4206228289/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-106778431/400000000) := cos_encl2 _ (8931/2048) (isub (-4206228289/10000000000) (-106778431/400000000) (imul_py (-1721763061/5000000000) (-1716081471/5000000000) pt57.1 hd8.1 (by norm_num)) (imul_nx (-762702167/10000000000) (762702167/10000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-9668151651/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9077675671/10000000000) := sin_encl2 _ (8931/2048) (iadd (-9668151651/10000000000) (-9077675671/10000000000) (imul_py (-146693811/156250000) (-4678711709/5000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-279747747/10000000000) (279747747/10000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4206228289/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-106778431/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-9668151651/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9077675671/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2379403/16000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-828772331/10000000000) := imul_px (-2379403/16000000) (-828772331/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-170910459/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2818294427/10000000000) := imul_px (-170910459/500000000) (-2818294427/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-4880059/100000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3434620213/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5315559527/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1128452283/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp61 rp62 h1 h2
  have hx9r : (177425884619824183/4000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2849800276806232967/64000000000000000) := imul_nn (177425884619824183/4000000000000000) (2849800276806232967/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (392251/1048576) (572357/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (471/1024) (90053/1048576) (by norm_num) hx9
  have hc9r : (4273207567/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1868387287/2000000000) := cos_encl2 _ (471/1024) (isub (4273207567/5000000000) (1868387287/2000000000) (imul_nn (8927653183/10000000000) (4480349193/5000000000) pt60.1 hd9.1 (by norm_num)) (imul_px (-381238049/10000000000) (381238049/10000000000) pt60.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (182660231/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2604343437/5000000000) := sin_encl2 _ (471/1024) (iadd (182660231/500000000) (2604343437/5000000000) (imul_nn (4319102/9765625) (2219565523/5000000000) pt60.2 hd9.1 (by norm_num)) (imul_px (-192388957/2500000000) (192388957/2500000000) pt60.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4273207567/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1868387287/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (182660231/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2604343437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (496652141/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (3113980297/10000000000) := imul_nn (496652141/2000000000) (3113980297/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1061481257/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (868114893/5000000000) := imul_nn (1061481257/10000000000) (868114893/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (399050961/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (654860051/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (398565049/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (215276961/200000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (74373498503677453/1600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1493226432807217293/32000000000000000) := imul_nn (74373498503677453/1600000000000000) (1493226432807217293/32000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2622629/1048576) (2811739/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (5307/2048) (94555/1048576) (by norm_num) hx10
  have hc10r : (-8995309999/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8017554907/10000000000) := cos_encl2 _ (5307/2048) (isub (-8995309999/10000000000) (-8017554907/10000000000) (imul_py (-8523760133/10000000000) (-8489104773/10000000000) pt63.1 hd10.1 (by norm_num)) (imul_px (-235774933/5000000000) (235774933/5000000000) pt63.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (443940553/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5997921059/10000000000) := sin_encl2 _ (5307/2048) (iadd (443940553/1000000000) (5997921059/10000000000) (imul_nn (520803283/1000000000) (5229293759/10000000000) pt63.2 hd10.1 (by norm_num)) (imul_nx (-7686273/100000000) (7686273/100000000) pt63.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-8995309999/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8017554907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (443940553/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5997921059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-2844568107/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2195541653/10000000000) := imul_px (-2844568107/10000000000) (-2195541653/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1215694793/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1896710059/10000000000) := imul_nn (1215694793/10000000000) (1896710059/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-424656651/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4353058857/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7592735577/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (12660558109/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp67 rp68 h1 h2
  have hx11r : (387260086556785591/8000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (3110070168820644111/64000000000000000) := imul_nn (387260086556785591/8000000000000000) (3110070168820644111/64000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (4640167/1048576) (4836953/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (9255/2048) (98393/1048576) (by norm_num) hx11
  have hc11r : (-1421150319/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-496056419/5000000000) := cos_encl2 _ (9255/2048) (isub (-1421150319/5000000000) (-496056419/5000000000) (imul_py (-1921436293/10000000000) (-1912977183/10000000000) pt66.1 hd11.1 (by norm_num)) (imul_nx (-184172869/2000000000) (184172869/2000000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-999396589/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4795082907/5000000000) := sin_encl2 _ (9255/2048) (iadd (-999396589/1000000000) (-4795082907/5000000000) (imul_py (-9813668151/10000000000) (-9770463553/10000000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-180297739/10000000000) (180297739/10000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1421150319/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-496056419/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-999396589/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4795082907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-428493117/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-128750071/5000000000) := imul_px (-428493117/5000000000) (-128750071/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (-188330957/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-1244550503/5000000000) := imul_px (-188330957/625000000) (-1244550503/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-106643721/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (819111743/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (915888053/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (10171457103/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp70 rp71 h1 h2
  have hx12r : (802624847881221349/16000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3222923924776194221/64000000000000000) := imul_nn (802624847881221349/16000000000000000) (3222923924776194221/64000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 7 (3241001/524288) (3342807/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (12859/2048) (50903/524288) (by norm_num) hx12
  have hc12r : (994852323/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10004153551/10000000000) := cos_encl2 _ (12859/2048) (isub (994852323/1000000000) (10004153551/10000000000) (imul_nn (4976386279/5000000000) (9999904223/10000000000) pt69.1 hd12.1 (by norm_num)) (imul_nx (-265583/625000000) (265583/625000000) pt69.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1014655371/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (463663833/5000000000) := sin_encl2 _ (12859/2048) (iadd (-1014655371/10000000000) (463663833/5000000000) (imul_py (-8753399/2000000000) (-4356071/1000000000) pt69.2 hd12.1 (by norm_num)) (imul_px (-121361047/1250000000) (121361047/1250000000) pt69.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (994852323/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (10004153551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1014655371/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (463663833/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (76836743/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (288795211/1000000000) := imul_nn (76836743/312500000) (288795211/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (-9153311/312500000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1338483/50000000) := imul_px (-9153311/312500000) (1338483/50000000) hp12 hs12 (by norm_num)
  have hS12 : (9405953/125000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (279340433/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4286534313/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (10439153703/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13r : (828478642459773477/16000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (332673931662877171/6400000000000000) := imul_nn (828478642459773477/16000000000000000) (332673931662877171/6400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (1587991/1048576) (1798377/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3307/2048) (105193/1048576) (by norm_num) hx13
  have hc13r : (-90099131/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (282542281/5000000000) := cos_encl2 _ (3307/2048) (isub (-90099131/625000000) (282542281/5000000000) (imul_py (-109839049/2500000000) (-218572669/5000000000) pt72.1 hd13.1 (by norm_num)) (imul_px (-10022299/100000000) (10022299/100000000) pt72.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (9895995707/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (10034419799/10000000000) := sin_encl2 _ (3307/2048) (iadd (9895995707/10000000000) (10034419799/10000000000) (imul_nn (9940071861/10000000000) (1998068729/2000000000) pt72.2 hd13.1 (by norm_num)) (imul_nx (-22038077/5000000000) (22038077/5000000000) pt72.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-90099131/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (282542281/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (9895995707/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (10034419799/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-19991213/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (156726343/10000000000) := imul_px (-19991213/500000000) (156726343/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (292264549/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (2783048809/10000000000) := imul_nn (292264549/1250000000) (2783048809/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (17632599/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (446264823/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1324930141/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (826387657/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp76 rp77 h1 h2
  have hx14r : (10655193968317817/200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (427857169564018643/8000000000000000) := imul_nn (10655193968317817/200000000000000) (427857169564018643/8000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 8 (3156719/1048576) (3373329/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (6377/2048) (108305/1048576) (by norm_num) hx14
  have hc14r : (-400994551/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9914074367/10000000000) := cos_encl2 _ (6377/2048) (isub (-400994551/400000000) (-9914074367/10000000000) (imul_py (-499806481/500000000) (-4971404261/5000000000) pt75.1 hd14.1 (by norm_num)) (imul_px (-5746831/2000000000) (5746831/2000000000) pt75.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-377882911/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (655336267/5000000000) := sin_encl2 _ (6377/2048) (iadd (-377882911/5000000000) (655336267/5000000000) (imul_nn (34588923/1250000000) (2173401/78125000) pt75.2 hd14.1 (by norm_num)) (imul_nx (-516238603/5000000000) (516238603/5000000000) pt75.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-400994551/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9914074367/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-377882911/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (655336267/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-2679258987/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1123375381/5000000000) := imul_px (-2679258987/10000000000) (-1123375381/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-100993511/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (175146079/5000000000) := imul_px (-100993511/5000000000) (175146079/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2326607007/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (2446743203/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (6422663683/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1357249467/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-2446743203/10000000000) (72706469/625000000) hM hS14 (by norm_num)
  have e2 := imul_nn (1296575231/100000000) (275055087297/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-18754812909/5000000000) (-7863627667/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (89701154079/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (244763880133/10000000000) := iadd (89701154079/10000000000) (244763880133/10000000000) (iadd (127210779897/10000000000) (276218390801/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-47150145127/10000000000) (99169560447/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-1357249467/2000000000) (-2809915361/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-706954577/2500000000) (1226022553/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (-24622159989/5000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (10878362609/1000000000) := isub (-24622159989/5000000000) (10878362609/1000000000) (isub (-22170114883/5000000000) (52977903891/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (491476729/5000000000) (669814747/5000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-4093393243/10000000000) (1419777903/2000000000) hT hi14 (by norm_num)
  have hY := iadd (-622087957/2000000000) (8438519009/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-54296857909/10000000000) (-45356281007/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (-175146079/10000000000) (100993511/10000000000) hM hi14 (by norm_num)
  have hYI := isub (-2719892571/500000000) (-2823820933/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4109768066407/10000000000) (-104385/256) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1297/512) hT h2s (by norm_num)
  have g1 := imul_nx (36644855983/400000000) (1101113302641/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-127918539/2500000000) (88736119/1000000000) hwi hi14 (by norm_num)
  have hZ := iadd (915609725419/10000000000) (1102000663831/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-6787107239/10000000000) (0) hwi hr14 (by norm_num)
  have g4 := imul_nx (-143961952487/10000000000) (16602396257/2000000000) hw hi14 (by norm_num)
  have hZI := isub (-22449772131/2500000000) (143961952487/10000000000) g3 g4 (by norm_num)
  have hPR2 : (90931952463/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (252878627787/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-27188270899/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (17104933523/1250000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (90931952463/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 14 σ t (1/2) (9/16) (1297/64) (2241951/8388608) (90931952463/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (323/16) ≤ t) (h4 : t ≤ (1297/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (323/16) ≤ t ∧ t ≤ (1297/64) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp78 rp79 h1 h2
  have hx2r : (111943269660280761/8000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (449505946593700849/32000000000000000) := imul_nn (111943269660280761/8000000000000000) (449505946593700849/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1495829/1048576) (1552619/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2977/2048) (28395/1048576) (by norm_num) hx2
  have hc2r : (449891519/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1438089077/10000000000) := cos_encl2 _ (2977/2048) (isub (449891519/5000000000) (1438089077/10000000000) (imul_nn (1168721721/10000000000) (584575197/5000000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-268938683/10000000000) (268938683/10000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4948058861/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9963079307/10000000000) := sin_encl2 _ (2977/2048) (iadd (4948058861/5000000000) (9963079307/10000000000) (imul_nn (9927777827/10000000000) (4965709601/5000000000) pt39.2 hd2.1 (by norm_num)) (imul_px (-6332021/2000000000) (6332021/2000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (449891519/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1438089077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4948058861/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9963079307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (291718487/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (486885117/5000000000) := imul_nn (291718487/5000000000) (486885117/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (3208418439/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (6746278947/10000000000) := imul_nn (3208418439/5000000000) (6746278947/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (5291718487/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5486885117/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3208418439/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (6746278947/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp80 rp81 h1 h2
  have hx3r : (177425884619749247/8000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1424900138403691703/64000000000000000) := imul_nn (177425884619749247/8000000000000000) (1424900138403691703/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3490343/1048576) (3580377/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (6905/2048) (45017/1048576) (by norm_num) hx3
  have hc3r : (-9834558027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-962984537/1000000000) := cos_encl2 _ (6905/2048) (isub (-9834558027/10000000000) (-962984537/1000000000) (imul_py (-9736688167/10000000000) (-972771523/1000000000) pt42.1 hd3.1 (by norm_num)) (imul_nx (-4893493/500000000) (4893493/500000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2697682991/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-74382391/400000000) := sin_encl2 _ (6905/2048) (iadd (-2697682991/10000000000) (-74382391/400000000) (imul_py (-227967181/1000000000) (-569392739/2500000000) pt42.2 hd3.1 (by norm_num)) (imul_nx (-418011181/10000000000) (418011181/10000000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9834558027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-962984537/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2697682991/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-74382391/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5301201101/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4846390183/10000000000) := imul_px (-5301201101/10000000000) (-4846390183/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-363538453/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-935856381/10000000000) := imul_px (-363538453/2500000000) (-935856381/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (5282235873/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6127380051/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2481341533/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2905211283/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp82 rp83 h1 h2
  have hx4r : (223886539320711717/8000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (89901189318682583/3200000000000000) := imul_nn (223886539320711717/8000000000000000) (89901189318682583/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1495829/524288) (1552619/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2977/1024) (28395/524288) (by norm_num) hx4
  have hc4r : (-9852389379/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9586580433/10000000000) := cos_encl2 _ (2977/1024) (isub (-9852389379/10000000000) (-9586580433/10000000000) (imul_py (-75989199/78125000) (-485617617/500000000) pt45.1 hd4.1 (by norm_num)) (imul_px (-125771907/10000000000) (125771907/10000000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (358414641/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2849050009/10000000000) := sin_encl2 _ (2977/1024) (iadd (358414641/2000000000) (2849050009/10000000000) (imul_nn (2318858681/10000000000) (2322264533/10000000000) pt45.2 hd4.1 (by norm_num)) (imul_nx (-131696369/2500000000) (131696369/2500000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-9852389379/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9586580433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (358414641/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2849050009/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-564667743/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-4030659191/10000000000) := imul_px (-564667743/1250000000) (-4030659191/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (753473711/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (653147811/5000000000) := imul_nn (753473711/10000000000) (653147811/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (764893929/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (104836043/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5716156777/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1779179547/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp84 rp85 h1 h2
  have hx5r : (519848445715912941/16000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (208744097242818203/6400000000000000) := imul_nn (519848445715912941/16000000000000000) (208744097242818203/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1126797/1048576) (1259123/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1165/1024) (66163/1048576) (by norm_num) hx5
  have hc5r : (1807900061/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2384797723/5000000000) := cos_encl2 _ (1165/1024) (isub (1807900061/5000000000) (2384797723/5000000000) (imul_nn (2094260237/5000000000) (2098437547/5000000000) pt48.1 hd5.1 (by norm_num)) (imul_px (-17897511/312500000) (17897511/312500000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (274806363/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9341500821/10000000000) := sin_encl2 _ (1165/1024) (iadd (274806363/312500000) (9341500821/10000000000) (imul_nn (9058617847/10000000000) (907668659/1000000000) pt48.2 hd5.1 (by norm_num)) (imul_px (-264814231/10000000000) (264814231/10000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1807900061/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2384797723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (274806363/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9341500821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1322354809/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1928905947/10000000000) := imul_nn (1322354809/10000000000) (1928905947/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3216031891/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3777862649/10000000000) := imul_nn (3216031891/10000000000) (3777862649/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1043624369/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4025626807/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2233047167/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (10894580837/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp86 rp87 h1 h2
  have hx6r : (578738308560360083/16000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (464782406317988333/12800000000000000) := imul_nn (578738308560360083/16000000000000000) (464782406317988333/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (4986173/1048576) (5132995/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (4941/1024) (73411/1048576) (by norm_num) hx6
  have hc6r : (17090463/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (910662221/5000000000) := cos_encl2 _ (4941/1024) (isub (17090463/400000000) (910662221/5000000000) (imul_nn (561456829/5000000000) (1125672359/10000000000) pt51.1 hd6.1 (by norm_num)) (imul_nx (-695652083/10000000000) (695652083/10000000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-312976551/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9833281203/10000000000) := sin_encl2 _ (4941/1024) (iadd (-312976551/312500000) (-9833281203/10000000000) (imul_py (-9936441101/10000000000) (-4956044867/5000000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-78808531/10000000000) (78808531/10000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (17090463/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (910662221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-312976551/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9833281203/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1089279/78125000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (132955841/2000000000) := imul_nn (1089279/78125000) (132955841/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-365554293/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-160444091/500000000) := imul_px (-365554293/1000000000) (-160444091/500000000) hp6 hs6 (by norm_num)
  have hS6 : (44533529/200000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1172601503/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2638322869/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (7685699017/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp88 rp89 h1 h2
  have hx7r : (628528978144564417/16000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (630961365831474147/16000000000000000) := imul_nn (628528978144564417/16000000000000000) (630961365831474147/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (830443/524288) (910357/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (425/256) (39957/524288) (by norm_num) hx7
  have hc7r : (-51609029/312500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-130740287/10000000000) := cos_encl2 _ (425/256) (isub (-51609029/312500000) (-130740287/10000000000) (imul_py (-446205223/5000000000) (-889818769/10000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-379539241/5000000000) (379539241/5000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9863162841/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1253514113/1250000000) := sin_encl2 _ (425/256) (iadd (9863162841/10000000000) (1253514113/1250000000) (imul_nn (9931175163/10000000000) (4980050291/5000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-34006161/5000000000) (34006161/5000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-51609029/312500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-130740287/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9863162841/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1253514113/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-552723893/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2421603/625000000) := imul_px (-552723893/10000000000) (-2421603/625000000) hp7 hc7 (by norm_num)
  have hi7 : (2923005943/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1678115277/5000000000) := imul_nn (2923005943/10000000000) (1678115277/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1673952557/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1162915091/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (8199651681/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (11041929571/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp90 rp91 h1 h2
  have hx8r : (671659617962285023/16000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2697035679559902919/64000000000000000) := imul_nn (671659617962285023/16000000000000000) (2697035679559902919/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (4487487/1048576) (4657857/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8931/2048) (85185/1048576) (by norm_num) hx8
  have hc8r : (-4206228289/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-106778431/400000000) := cos_encl2 _ (8931/2048) (isub (-4206228289/10000000000) (-106778431/400000000) (imul_py (-1721763061/5000000000) (-1716081471/5000000000) pt57.1 hd8.1 (by norm_num)) (imul_nx (-762702167/10000000000) (762702167/10000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-9668151651/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9077675671/10000000000) := sin_encl2 _ (8931/2048) (iadd (-9668151651/10000000000) (-9077675671/10000000000) (imul_py (-146693811/156250000) (-4678711709/5000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-279747747/10000000000) (279747747/10000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4206228289/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-106778431/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-9668151651/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9077675671/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-130588507/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-145553287/2000000000) := imul_px (-130588507/1000000000) (-145553287/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-600323807/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-618704321/2500000000) := imul_px (-600323807/2000000000) (-618704321/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (368067487/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3923893929/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2599016323/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (8567112287/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp92 rp93 h1 h2
  have hx9r : (177425884619824183/4000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2849800276806232967/64000000000000000) := imul_nn (177425884619824183/4000000000000000) (2849800276806232967/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (392251/1048576) (572357/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (471/1024) (90053/1048576) (by norm_num) hx9
  have hc9r : (4273207567/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1868387287/2000000000) := cos_encl2 _ (471/1024) (isub (4273207567/5000000000) (1868387287/2000000000) (imul_nn (8927653183/10000000000) (4480349193/5000000000) pt60.1 hd9.1 (by norm_num)) (imul_px (-381238049/10000000000) (381238049/10000000000) pt60.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (182660231/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2604343437/5000000000) := sin_encl2 _ (471/1024) (iadd (182660231/500000000) (2604343437/5000000000) (imul_nn (4319102/9765625) (2219565523/5000000000) pt60.2 hd9.1 (by norm_num)) (imul_px (-192388957/2500000000) (192388957/2500000000) pt60.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4273207567/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1868387287/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (182660231/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2604343437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2164622643/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (678602873/2500000000) := imul_nn (2164622643/10000000000) (678602873/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (462638973/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1513446341/10000000000) := imul_nn (462638973/5000000000) (1513446341/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (253269013/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6638305421/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (11959591/19531250) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2520139657/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp94 rp95 h1 h2
  have hx10r : (74373498503677453/1600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1493226432807217293/32000000000000000) := imul_nn (74373498503677453/1600000000000000) (1493226432807217293/32000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2622629/1048576) (2811739/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (5307/2048) (94555/1048576) (by norm_num) hx10
  have hc10r : (-8995309999/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8017554907/10000000000) := cos_encl2 _ (5307/2048) (isub (-8995309999/10000000000) (-8017554907/10000000000) (imul_py (-8523760133/10000000000) (-8489104773/10000000000) pt63.1 hd10.1 (by norm_num)) (imul_px (-235774933/5000000000) (235774933/5000000000) pt63.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (443940553/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5997921059/10000000000) := sin_encl2 _ (5307/2048) (iadd (443940553/1000000000) (5997921059/10000000000) (imul_nn (520803283/1000000000) (5229293759/10000000000) pt63.2 hd10.1 (by norm_num)) (imul_nx (-7686273/100000000) (7686273/100000000) pt63.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-8995309999/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8017554907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (443940553/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5997921059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-615823637/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1901260509/10000000000) := imul_px (-615823637/2500000000) (-1901260509/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (105274819/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1642483277/10000000000) := imul_nn (105274819/1000000000) (1642483277/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (34697791/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (296065307/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3588029391/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2344608381/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp96 rp97 h1 h2
  have hx11r : (387260086556785591/8000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (3110070168820644111/64000000000000000) := imul_nn (387260086556785591/8000000000000000) (3110070168820644111/64000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (4640167/1048576) (4836953/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (9255/2048) (98393/1048576) (by norm_num) hx11
  have hc11r : (-1421150319/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-496056419/5000000000) := cos_encl2 _ (9255/2048) (isub (-1421150319/5000000000) (-496056419/5000000000) (imul_py (-1921436293/10000000000) (-1912977183/10000000000) pt66.1 hd11.1 (by norm_num)) (imul_nx (-184172869/2000000000) (184172869/2000000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-999396589/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4795082907/5000000000) := sin_encl2 _ (9255/2048) (iadd (-999396589/1000000000) (-4795082907/5000000000) (imul_py (-9813668151/10000000000) (-9770463553/10000000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-180297739/10000000000) (180297739/10000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1421150319/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-496056419/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-999396589/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4795082907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-147542423/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-11083077/500000000) := imul_px (-147542423/2000000000) (-11083077/500000000) hp11 hc11 (by norm_num)
  have hi11 : (-1296954589/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-428534103/2000000000) := imul_px (-1296954589/5000000000) (-428534103/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (-668316533/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1128845843/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1145537401/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (958037139/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp98 rp99 h1 h2
  have hx12r : (802624847881221349/16000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3222923924776194221/64000000000000000) := imul_nn (802624847881221349/16000000000000000) (3222923924776194221/64000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 7 (3241001/524288) (3342807/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (12859/2048) (50903/524288) (by norm_num) hx12
  have hc12r : (994852323/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10004153551/10000000000) := cos_encl2 _ (12859/2048) (isub (994852323/1000000000) (10004153551/10000000000) (imul_nn (4976386279/5000000000) (9999904223/10000000000) pt69.1 hd12.1 (by norm_num)) (imul_nx (-265583/625000000) (265583/625000000) pt69.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1014655371/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (463663833/5000000000) := sin_encl2 _ (12859/2048) (iadd (-1014655371/10000000000) (463663833/5000000000) (imul_py (-8753399/2000000000) (-4356071/1000000000) pt69.2 hd12.1 (by norm_num)) (imul_px (-121361047/1250000000) (121361047/1250000000) pt69.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (994852323/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (10004153551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1014655371/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (463663833/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (2105086817/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (1236263891/5000000000) := imul_nn (2105086817/10000000000) (1236263891/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-1253861/50000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (229189147/10000000000) := imul_px (-1253861/50000000) (229189147/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (359192571/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3493955577/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1082844351/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (9809560537/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-305721113/1000000000) (-67348607/1250000000) hM hS12 (by norm_num)
  have e2 := imul_nn (87439681343/10000000000) (99398437629/5000000000) hT hI12 (by norm_num)
  have e3 := icmul (6315260451/2500000000) (3708791673/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (109643512017/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (113964209893/5000000000) := iadd (109643512017/10000000000) (113964209893/5000000000) (iadd (84382470213/10000000000) (99129043201/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7251200027/2500000000) (141614386981/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-858336547/2000000000) (-812133263/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (-3761583/12500000) (687567441/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (2787879687/1000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (37228834029/2500000000) := isub (2787879687/1000000000) (37228834029/2500000000) (isub (15314533317/5000000000) (36476517429/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-216346181/2000000000) (-197351889/2500000000) hM hr12 (by norm_num)
  have u2 := imul_px (-2541027683/5000000000) (1161165327/2500000000) hT hi12 (by norm_num)
  have hY := iadd (-6163786271/10000000000) (481906719/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (21248220059/5000000000) (50107320833/10000000000) hT hr12 (by norm_num)
  have v2 := imul_nx (-25067563/2500000000) (54856419/5000000000) hM hi12 (by norm_num)
  have hYI := isub (529834091/125000000) (10041518217/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4109689941407/10000000000) (-104383/256) hm hsq (by norm_num)
  have hwi := imul_nn (323/128) (1297/256) hT h2s (by norm_num)
  have g1 := imul_py (-508066127777/5000000000) (-214585231659/2500000000) hw hr12 (by norm_num)
  have g2 := imul_px (-635256921/5000000000) (1161165327/10000000000) hwi hi12 (by norm_num)
  have hZ := iadd (-254350692349/2500000000) (-857179761309/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2656027507/5000000000) (12526830209/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (-94189633211/10000000000) (103059598793/10000000000) hw hi12 (by norm_num)
  have hZI := isub (-97747543779/10000000000) (5335823171/500000000) g3 g4 (by norm_num)
  have hPR2 : (100650588131/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (225057675691/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2096198939/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (32115764757/2500000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (100650588131/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2096198939/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (9/16) (5/8) (1297/64) (4146491/16777216) (100650588131/10000000000) (2096198939/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1297/64) ≤ t) (h4 : t ≤ (2599/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1297/64) ≤ t ∧ t ≤ (2599/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (449505946592520579/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (900744761138803783/64000000000000000) := imul_nn (449505946592520579/32000000000000000) (900744761138803783/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1552429/1048576) (1581011/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (765/512) (14291/1048576) (by norm_num) hx2
  have hc2r : (629846019/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (22542397/250000000) := cos_encl2 _ (765/512) (isub (629846019/10000000000) (22542397/250000000) (imul_nn (765735387/10000000000) (47862907/625000000) pt100.1 hd2.1 (by norm_num)) (imul_px (-16986171/1250000000) (16986171/1250000000) pt100.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9959270737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1247633881/1250000000) := sin_encl2 _ (765/512) (iadd (9959270737/10000000000) (1247633881/1250000000) (imul_nn (2492426971/2500000000) (9970633901/10000000000) pt100.2 hd2.1 (by norm_num)) (imul_px (-10437147/10000000000) (10437147/10000000000) pt100.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (629846019/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (22542397/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9959270737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1247633881/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (426486123/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (318797711/5000000000) := imul_nn (426486123/10000000000) (318797711/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (6743697089/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3528842343/5000000000) := imul_nn (6743697089/10000000000) (3528842343/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (10426486123/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5318797711/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (6743697089/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3528842343/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (712450069200664933/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2855293338250728401/128000000000000000) := imul_nn (712450069200664933/32000000000000000) (2855293338250728401/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3580369/1048576) (3625519/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (7037/2048) (22575/1048576) (by norm_num) hx3
  have hc3r : (-1204014989/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95049439/100000000) := cos_encl2 _ (7037/2048) (isub (-1204014989/1250000000) (-95049439/100000000) (imul_py (-2392410201/2500000000) (-298981969/312500000) pt101.1 hd3.1 (by norm_num)) (imul_nx (-15619777/2500000000) (15619777/2500000000) pt101.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-3108090593/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2695364651/10000000000) := sin_encl2 _ (7037/2048) (iadd (-3108090593/10000000000) (-2695364651/10000000000) (imul_py (-90689497/312500000) (-145069567/500000000) pt101.2 hd3.1 (by norm_num)) (imul_nx (-206026689/10000000000) (206026689/10000000000) pt101.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1204014989/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-95049439/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-3108090593/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2695364651/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5561108647/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5123523707/10000000000) := imul_px (-5561108647/10000000000) (-5123523707/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-358891493/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-726451667/5000000000) := imul_px (-358891493/2000000000) (-726451667/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1216344369/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1102814343/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (618654953/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (700597669/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (899011893185644263/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (180148952227645361/6400000000000000) := imul_nn (899011893185644263/32000000000000000) (180148952227645361/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (3104859/1048576) (3162021/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (765/256) (28581/1048576) (by norm_num) hx4
  have hc4r : (-9924332607/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9837412407/10000000000) := cos_encl2 _ (765/256) (isub (-9924332607/10000000000) (-9837412407/10000000000) (imul_py (-4941354039/5000000000) (-1234879617/1250000000) pt102.1 hd4.1 (by norm_num)) (imul_px (-41624529/10000000000) (41624529/10000000000) pt102.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1257175357/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (449121977/2500000000) := sin_encl2 _ (765/256) (iadd (1257175357/10000000000) (449121977/2500000000) (imul_nn (190818499/1250000000) (1527115273/10000000000) pt102.2 hd4.1 (by norm_num)) (imul_nx (-53874527/2000000000) (53874527/2000000000) pt102.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-9924332607/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9837412407/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1257175357/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (449121977/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-4962167487/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-4510472037/10000000000) := imul_px (-4962167487/10000000000) (-4510472037/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (288208629/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (898244169/10000000000) := imul_nn (288208629/5000000000) (898244169/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (-96790011/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (501799839/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2762828441/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6503025521/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (2087440972425817599/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (418292913441853901/12800000000000000) := imul_nn (2087440972425817599/64000000000000000) (418292913441853901/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (629321/524288) (662455/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (2523/2048) (16567/524288) (by norm_num) hx5
  have hc5r : (756116607/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3622168251/10000000000) := cos_encl2 _ (2523/2048) (isub (756116607/2500000000) (3622168251/10000000000) (imul_nn (3322487549/10000000000) (332414713/1000000000) pt103.1 hd5.1 (by norm_num)) (imul_px (-298021121/10000000000) (298021121/10000000000) pt103.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9321584729/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (596023317/625000000) := sin_encl2 _ (2523/2048) (iadd (9321584729/10000000000) (596023317/625000000) (imul_nn (2356656151/2500000000) (9431333197/10000000000) pt103.2 hd5.1 (by norm_num)) (imul_px (-840319/80000000) (840319/80000000) pt103.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (756116607/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3622168251/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9321584729/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (596023317/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1223145033/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (404970879/2500000000) := imul_nn (1223145033/10000000000) (404970879/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (1884902731/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (133274917/312500000) := imul_nn (1884902731/5000000000) (133274917/312500000) hp5 hs5 (by norm_num)
  have hS5 : (563177511/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1311741597/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1161932793/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2153564573/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (2323912031587575937/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (931356572105205611/25600000000000000) := imul_nn (2323912031587575937/64000000000000000) (931356572105205611/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (2566471/524288) (2603193/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10097/2048) (18361/524288) (by norm_num) hx6
  have hc6r : (181743167/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2502628029/10000000000) := cos_encl2 _ (10097/2048) (isub (181743167/1000000000) (2502628029/10000000000) (imul_nn (2159367349/10000000000) (43213847/200000000) pt104.1 hd6.1 (by norm_num)) (imul_nx (-341935679/10000000000) (341935679/10000000000) pt104.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9839449681/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2420530943/2500000000) := sin_encl2 _ (10097/2048) (iadd (-9839449681/10000000000) (-2420530943/2500000000) (imul_py (-1952756089/2000000000) (-609862063/625000000) pt104.2 hd6.1 (by norm_num)) (imul_px (-18917309/2500000000) (18917309/2500000000) pt104.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (181743167/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2502628029/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9839449681/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2420530943/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (66335781/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1021693951/10000000000) := imul_nn (66335781/1000000000) (1021693951/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-4016939831/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-883487469/2500000000) := imul_px (-4016939831/10000000000) (-883487469/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (27964263/156250000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (729035429/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5278522513/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (7233872989/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (2523845463323529563/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1264355119349268549/32000000000000000) := imul_nn (2523845463323529563/64000000000000000) (1264355119349268549/32000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1820179/1048576) (1900013/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3633/2048) (39917/1048576) (by norm_num) hx7
  have hc7r : (-2390205721/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-821520539/5000000000) := cos_encl2 _ (3633/2048) (isub (-2390205721/10000000000) (-821520539/5000000000) (imul_py (-2017354267/10000000000) (-503973133/2500000000) pt105.1 hd7.1 (by norm_num)) (imul_px (-186425727/5000000000) (186425727/5000000000) pt105.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1942101487/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9871196807/10000000000) := sin_encl2 _ (3633/2048) (iadd (1942101487/2000000000) (9871196807/10000000000) (imul_nn (978730371/1000000000) (2448600133/2500000000) pt105.2 hd7.1 (by norm_num)) (imul_nx (-3071851/400000000) (3071851/400000000) pt105.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2390205721/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-821520539/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1942101487/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9871196807/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-225853297/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-274948029/5000000000) := imul_px (-225853297/2500000000) (-274948029/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (812482693/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3730963109/10000000000) := imul_nn (812482693/2500000000) (3730963109/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (221574911/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3095281087/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1705690657/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5482418049/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp58 rp59 h1 h2
  have hx8r : (2697035679557534597/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5404468566828209473/128000000000000000) := imul_nn (2697035679557534597/64000000000000000) (5404468566828209473/128000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (1164461/262144) (1185875/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (9181/2048) (10707/262144) (by norm_num) hx8
  have hc8r : (-668108209/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3000113/16000000) := cos_encl2 _ (9181/2048) (isub (-668108209/2500000000) (-3000113/16000000) (imul_py (-568675103/2500000000) (-2272803049/10000000000) pt106.1 hd8.1 (by norm_num)) (imul_nx (-49716553/1250000000) (49716553/1250000000) pt106.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-9830758573/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-385472821/400000000) := sin_encl2 _ (9181/2048) (iadd (-9830758573/10000000000) (-385472821/400000000) (imul_py (-1217231349/1250000000) (-4864864153/5000000000) pt106.2 hd8.1 (by norm_num)) (imul_nx (-92907781/10000000000) (92907781/10000000000) pt106.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-668108209/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3000113/16000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-9830758573/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-385472821/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-944848073/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-582142531/10000000000) := imul_px (-944848073/10000000000) (-582142531/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-434462429/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-598377791/2000000000) := imul_px (-434462429/1250000000) (-598377791/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-58548429/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (628284639/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5052753853/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7972947143/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp61 rp62 h1 h2
  have hx9r : (712450069200965837/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (5710586676499151489/128000000000000000) := imul_nn (712450069200965837/16000000000000000) (5710586676499151489/128000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (572341/1048576) (662603/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (603/1024) (45131/1048576) (by norm_num) hx9
  have hc9r : (4034473841/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2138689503/2500000000) := cos_encl2 _ (603/1024) (isub (4034473841/5000000000) (2138689503/2500000000) (imul_nn (2077000427/2500000000) (4157851993/5000000000) pt107.1 hd9.1 (by norm_num)) (imul_px (-119527013/5000000000) (119527013/5000000000) pt107.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (5191138993/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2956051927/5000000000) := sin_encl2 _ (603/1024) (iadd (5191138993/10000000000) (2956051927/5000000000) (imul_nn (1109809837/2000000000) (2777096831/5000000000) pt107.2 hd9.1 (by norm_num)) (imul_px (-22369387/625000000) (22369387/625000000) pt107.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4034473841/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2138689503/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (5191138993/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2956051927/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1172263481/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (712896841/2500000000) := imul_nn (1172263481/5000000000) (712896841/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (754173023/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (78828089/400000000) := imul_nn (754173023/5000000000) (78828089/400000000) hp9 hs9 (by norm_num)
  have hS9 : (2285978533/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (33529537/62500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6561099899/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1242956171/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (298645286561206367/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2992209328346921931/64000000000000000) := imul_nn (298645286561206367/6400000000000000) (2992209328346921931/64000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2811257/1048576) (2905735/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (5583/2048) (47239/1048576) (by norm_num) hx10
  have hc10r : (-583182811/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8957934133/10000000000) := cos_encl2 _ (5583/2048) (isub (-583182811/625000000) (-8957934133/10000000000) (imul_py (-9149071699/10000000000) (-913978741/1000000000) pt108.1 hd10.1 (by norm_num)) (imul_px (-181853277/10000000000) (181853277/10000000000) pt108.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3620375379/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2224407203/5000000000) := sin_encl2 _ (5583/2048) (iadd (3620375379/10000000000) (2224407203/5000000000) (imul_nn (4032546741/10000000000) (1009160761/2500000000) pt108.2 hd10.1 (by norm_num)) (imul_nx (-206085681/5000000000) (206085681/5000000000) pt108.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-583182811/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8957934133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3620375379/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2224407203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-2950698931/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-306632099/1250000000) := imul_px (-2950698931/10000000000) (-306632099/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (123926263/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (281367859/2000000000) := imul_nn (123926263/1250000000) (281367859/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (-332360199/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (363958641/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7552510003/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (11350488663/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp67 rp68 h1 h2
  have hx11r : (1555035084409135949/32000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6232129814005284537/128000000000000000) := imul_nn (1555035084409135949/32000000000000000) (6232129814005284537/128000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (1209043/262144) (1233709/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4771/1024) (12333/262144) (by norm_num) hx11
  have hc11r : (-1001642657/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2458101/400000000) := cos_encl2 _ (4771/1024) (isub (-1001642657/10000000000) (-2458101/400000000) (imul_py (-106368377/2000000000) (-531253297/10000000000) pt109.1 hd11.1 (by norm_num)) (imul_nx (-117450193/2500000000) (117450193/2500000000) pt109.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-5005434291/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-994977453/1000000000) := sin_encl2 _ (4771/1024) (iadd (-5005434291/5000000000) (-994977453/1000000000) (imul_py (-2496461799/2500000000) (-2493698979/2500000000) pt109.2 hd11.1 (by norm_num)) (imul_nx (-12510693/5000000000) (12510693/5000000000) pt109.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1001642657/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2458101/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-5005434291/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-994977453/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-302006747/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1993729/1250000000) := imul_px (-302006747/10000000000) (-1993729/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (-754597917/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-1291218227/5000000000) := imul_px (-754597917/2500000000) (-1291218227/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-193345429/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (22622807/78125000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (906823667/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8768052209/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp70 rp71 h1 h2
  have hx12r : (3222923924773820711/64000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (6458272382801332907/128000000000000000) := imul_nn (3222923924773820711/64000000000000000) (6458272382801332907/128000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (12117/131072) (24875/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (289/2048) (6379/131072) (by norm_num) hx12
  have hc12r : (9820426027/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9969049501/10000000000) := cos_encl2 _ (289/2048) (isub (9820426027/10000000000) (9969049501/10000000000) (imul_nn (9888875209/10000000000) (9900600319/10000000000) pt110.1 hd12.1 (by norm_num)) (imul_px (-34224591/5000000000) (34224591/5000000000) pt110.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (36917881/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (236036959/1250000000) := sin_encl2 _ (289/2048) (iadd (36917881/400000000) (236036959/1250000000) (imul_nn (87799283/625000000) (1406454169/10000000000) pt110.2 hd12.1 (by norm_num)) (imul_px (-481841503/10000000000) (481841503/10000000000) pt110.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (9820426027/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (9969049501/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (36917881/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (236036959/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (1213558287/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (1438909219/5000000000) := imul_nn (1213558287/5000000000) (1438909219/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (45621239/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (34069021/625000000) := imul_nn (45621239/2000000000) (34069021/625000000) hp12 hs12 (by norm_num)
  have hS12 : (1460389429/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2886768867/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (476222453/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1862631309/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13r : (3326739316626396903/64000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (666630338004485557/12800000000000000) := imul_nn (3326739316626396903/64000000000000000) (666630338004485557/12800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (56191/32768) (59489/32768) hx13r (by norm_num)
  have hd13 := dtrig _ (3615/2048) (1649/32768) (by norm_num) hx13
  have hc13r : (-2424955461/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-89686683/625000000) := cos_encl2 _ (3615/2048) (isub (-2424955461/10000000000) (-89686683/625000000) (imul_py (-96559693/500000000) (-1928748529/10000000000) pt111.1 hd13.1 (by norm_num)) (imul_px (-493761601/10000000000) (493761601/10000000000) pt111.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (9702144349/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9908937069/10000000000) := sin_encl2 _ (3615/2048) (iadd (9702144349/10000000000) (9908937069/10000000000) (imul_nn (9799328757/10000000000) (9811752661/10000000000) pt111.2 hd13.1 (by norm_num)) (imul_nx (-12148051/1250000000) (12148051/1250000000) pt111.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2424955461/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-89686683/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (9702144349/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (9908937069/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-168140499/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-84760709/2500000000) := imul_px (-168140499/2500000000) (-84760709/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (2292315337/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (2748246143/10000000000) := imul_nn (2292315337/10000000000) (2748246143/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (787827433/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (2717247449/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7054539867/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (188459417/156250000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-2717247449/10000000000) (-344674501/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (35741164873/2500000000) (30612876549/1250000000) hT hI13 (by norm_num)
  have e3 := icmul (-2185826487/2500000000) (-1101889217/2500000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (26300821219/2000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (240150781023/10000000000) := iadd (26300821219/2000000000) (240150781023/10000000000) (iadd (140247412043/10000000000) (244558337891/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15965815321/10000000000) (176553153/16000000) hT hS13 (by norm_num)
  have f2 := imul_py (-188459417/312500000) (-3086361191/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (29800099381/10000000000) (35727199859/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-16675023347/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (21644080647/2500000000) := isub (-16675023347/10000000000) (21644080647/2500000000) (isub (148845129/78125000) (116376421969/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (3708281/250000000) (168140499/5000000000) hM hr13 (by norm_num)
  have u2 := imul_nn (46455203001/10000000000) (55802279107/10000000000) hT hi13 (by norm_num)
  have hY := iadd (46603534241/10000000000) (11227712021/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6828080577/5000000000) (-6870914973/10000000000) hT hr13 (by norm_num)
  have v2 := imul_py (-21470673/156250000) (-1002887959/10000000000) hM hi13 (by norm_num)
  have hYI := isub (-2530654639/2000000000) (-5496791901/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4125615844727/10000000000) (-2054571533203/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (2599/1024) hT h2s (by norm_num)
  have g1 := imul_nx (34829387969/2500000000) (138736621363/5000000000) hw hr13 (by norm_num)
  have g2 := imul_nn (0) (6975284889/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (34829387969/2500000000) (56889705523/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-341404029/2000000000) (0) hwi hr13 (by norm_num)
  have g4 := imul_py (-566910391639/5000000000) (-117743145913/1250000000) hw hi13 (by norm_num)
  have hZI := isub (940238147159/10000000000) (566910391639/5000000000) g3 g4 (by norm_num)
  have hPR2 : (104327887271/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (218672401901/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1974864947/2500000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (100171041131/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (104327887271/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 13 σ t (1/2) (9/16) (2599/128) (4653165/16777216) (104327887271/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (2599/128) ≤ t) (h4 : t ≤ (651/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2599/128) ≤ t ∧ t ≤ (651/32) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (900744761136438693/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (225619407272551467/16000000000000000) := imul_nn (900744761136438693/64000000000000000) (225619407272551467/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (790503/524288) (804889/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (779/512) (7193/524288) (by norm_num) hx2
  have hc2r : (177922243/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (314974253/5000000000) := cos_encl2 _ (779/512) (isub (177922243/5000000000) (314974253/5000000000) (imul_nn (4928733/100000000) (123229923/2500000000) pt112.1 hd2.1 (by norm_num)) (imul_px (-68514407/5000000000) (68514407/5000000000) pt112.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9980141491/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4997303381/5000000000) := sin_encl2 _ (779/512) (iadd (9980141491/10000000000) (4997303381/5000000000) (imul_nn (2496726033/2500000000) (9987844121/10000000000) pt112.2 hd2.1 (by norm_num)) (imul_px (-6762641/10000000000) (6762641/10000000000) pt112.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (177922243/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (314974253/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9980141491/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4997303381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (120476061/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (222720483/5000000000) := imul_nn (120476061/5000000000) (222720483/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1689457313/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (7067255883/10000000000) := imul_nn (1689457313/2500000000) (7067255883/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (5120476061/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5222720483/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1689457313/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (7067255883/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (1427646669122997811/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (715196599923518349/32000000000000000) := imul_nn (1427646669122997811/64000000000000000) (715196599923518349/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (453171/131072) (458829/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (7125/2048) (2829/131072) (by norm_num) hx3
  have hc3r : (-4753799787/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93624989/100000000) := cos_encl2 _ (7125/2048) (isub (-4753799787/5000000000) (-93624989/100000000) (imul_py (-1887229639/2000000000) (-9433950279/10000000000) pt113.1 hd3.1 (by norm_num)) (imul_nx (-71451379/10000000000) (71451379/10000000000) pt113.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1757059941/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-621203501/2000000000) := sin_encl2 _ (7125/2048) (iadd (-1757059941/5000000000) (-621203501/2000000000) (imul_py (-1655227119/5000000000) (-3309683149/10000000000) pt113.2 hd3.1 (by norm_num)) (imul_nx (-50916411/2500000000) (50916411/2500000000) pt113.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4753799787/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-93624989/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1757059941/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-621203501/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-219568671/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5046740473/10000000000) := imul_px (-219568671/400000000) (-5046740473/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-507219663/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1674260731/10000000000) := imul_px (-507219663/2500000000) (-1674260731/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4751735347/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5398700493/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (23644753/50000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (337062197/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (1801489522274085921/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (45123881454481389/1600000000000000) := imul_nn (1801489522274085921/64000000000000000) (45123881454481389/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (790435/262144) (804701/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (6231/2048) (7133/262144) (by norm_num) hx4
  have hc4r : (-2494462149/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4960157861/5000000000) := cos_encl2 _ (6231/2048) (isub (-2494462149/2500000000) (-4960157861/5000000000) (imul_py (-2487731017/2500000000) (-39788961/40000000) pt114.1 hd4.1 (by norm_num)) (imul_px (-1682783/625000000) (1682783/625000000) pt114.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (28734667/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (630133483/5000000000) := sin_encl2 _ (6231/2048) (iadd (28734667/400000000) (630133483/5000000000) (imul_nn (30910427/312500000) (989499977/10000000000) pt114.2 hd4.1 (by norm_num)) (imul_nx (-270766989/10000000000) (270766989/10000000000) pt114.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2494462149/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4960157861/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (28734667/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (630133483/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-311807843/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-4548483363/10000000000) := imul_px (-311807843/625000000) (-4548483363/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (329372467/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (315066817/5000000000) := imul_nn (329372467/10000000000) (315066817/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (-237190141/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (85021713/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5058323067/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3011564393/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (4182929134413801033/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (104774408099517849/3200000000000000) := imul_nn (4182929134413801033/128000000000000000) (104774408099517849/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1324125/1048576) (1390499/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2651/2048) (33187/1048576) (by norm_num) hx5
  have hc5r : (24227293/100000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (606613671/2000000000) := cos_encl2 _ (2651/2048) (isub (24227293/100000000) (606613671/2000000000) (imul_nn (681803881/2500000000) (2728582131/10000000000) pt115.1 hd5.1 (by norm_num)) (imul_px (-19030389/625000000) (19030389/625000000) pt115.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9529365643/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9706901087/10000000000) := sin_encl2 _ (2651/2048) (iadd (9529365643/10000000000) (9706901087/10000000000) (imul_nn (2403931037/2500000000) (4810271291/5000000000) pt115.2 hd5.1 (by norm_num)) (imul_px (-17271701/2000000000) (17271701/2000000000) pt115.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (24227293/100000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (606613671/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9529365643/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9706901087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (979792429/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1356429931/10000000000) := imul_nn (979792429/10000000000) (1356429931/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (770767111/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4341059821/10000000000) := imul_nn (770767111/2000000000) (4341059821/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (46412643/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2206647061/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4456079311/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (10364188607/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (4656782860521287479/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (233287082893608639/6400000000000000) := imul_nn (4656782860521287479/128000000000000000) (233287082893608639/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (162687/32768) (164993/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (5) (1153/32768) (by norm_num) hx6
  have hc6r : (19979611/80000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3174036311/10000000000) := cos_encl2 _ (5) (isub (19979611/80000000) (3174036311/10000000000) (imul_nn (2834865831/10000000000) (567324371/2000000000) pt116.1 hd6.1 (by norm_num)) (imul_nx (-42176807/1250000000) (42176807/1250000000) pt116.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9689054301/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9483494929/10000000000) := sin_encl2 _ (5) (iadd (-9689054301/10000000000) (-9483494929/10000000000) (imul_py (-9589242747/10000000000) (-9583306483/10000000000) pt116.2 hd6.1 (by norm_num)) (imul_px (-49905777/5000000000) (49905777/5000000000) pt116.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (19979611/80000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3174036311/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9689054301/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9483494929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (36462529/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (323948831/2500000000) := imul_nn (36462529/400000000) (323948831/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-1977770577/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-865362717/2500000000) := imul_px (-1977770577/5000000000) (-865362717/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1654165513/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (700488477/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1239154367/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (6902737739/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (5057420477392331021/128000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (316696876758897201/8000000000000000) := imul_nn (5057420477392331021/128000000000000000) (316696876758897201/8000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (59375/32768) (61873/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (3789/2048) (1249/32768) (by norm_num) hx7
  have hc7r : (-780808743/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2388444771/10000000000) := cos_encl2 _ (3789/2048) (isub (-780808743/2500000000) (-2388444771/10000000000) (imul_py (-2756841201/10000000000) (-1377419271/5000000000) pt117.1 hd7.1 (by norm_num)) (imul_px (-366393771/10000000000) (366393771/10000000000) pt117.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4750209511/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9717563867/10000000000) := sin_encl2 _ (3789/2048) (iadd (4750209511/5000000000) (9717563867/10000000000) (imul_nn (2401375009/2500000000) (9612482853/10000000000) pt117.2 hd7.1 (by norm_num)) (imul_nx (-52540507/5000000000) (52540507/5000000000) pt117.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-780808743/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2388444771/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4750209511/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9717563867/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1180472307/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-399684579/5000000000) := imul_px (-1180472307/10000000000) (-399684579/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (317961799/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1836447647/5000000000) := imul_nn (317961799/1000000000) (1836447647/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (236846603/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2703073227/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4068117729/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (10575633033/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp58 rp59 h1 h2
  have hx8r : (5404468566823463699/128000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1353716443634153277/32000000000000000) := imul_nn (5404468566823463699/128000000000000000) (1353716443634153277/32000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (2371509/524288) (2414155/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (9347/2048) (21323/524288) (by norm_num) hx8
  have hc8r : (-75241207/400000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268835597/2500000000) := cos_encl2 _ (9347/2048) (isub (-75241207/400000000) (-268835597/2500000000) (imul_py (-295759559/2000000000) (-92348423/625000000) pt118.1 hd8.1 (by norm_num)) (imul_nx (-20111619/500000000) (20111619/500000000) pt118.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-9950196733/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-392869227/400000000) := sin_encl2 _ (9347/2048) (iadd (-9950196733/10000000000) (-392869227/400000000) (imul_py (-4945026721/5000000000) (-4940936983/5000000000) pt118.2 hd8.1 (by norm_num)) (imul_nx (-60143291/10000000000) (60143291/10000000000) pt118.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-75241207/400000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-268835597/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-9950196733/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-392869227/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-332522433/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-166927723/5000000000) := imul_px (-332522433/5000000000) (-166927723/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-703585443/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-9529053/31250000) := imul_px (-703585443/2000000000) (-9529053/31250000) hp8 hs8 (by norm_num)
  have hS8 : (-9567583/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2369217781/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4618308243/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7526336073/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp61 rp62 h1 h2
  have hx9r : (1427646669123600779/32000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1430393199846459261/32000000000000000) := imul_nn (1427646669123600779/32000000000000000) (1430393199846459261/32000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (662339/1048576) (752829/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (691/1024) (45245/1048576) (by norm_num) hx9
  have hc9r : (3765724939/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4038930487/5000000000) := cos_encl2 _ (691/1024) (isub (3765724939/5000000000) (4038930487/5000000000) (imul_nn (7801020987/10000000000) (1561657973/2000000000) pt119.1 hd9.1 (by norm_num)) (imul_px (-269571109/10000000000) (269571109/10000000000) pt119.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (590471251/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6584368087/10000000000) := sin_encl2 _ (691/1024) (iadd (590471251/1000000000) (6584368087/10000000000) (imul_nn (6241632367/10000000000) (624744823/1000000000) pt119.2 hd9.1 (by norm_num)) (imul_px (-336919857/10000000000) (336919857/10000000000) pt119.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3765724939/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4038930487/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (590471251/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6584368087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2188350699/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2692621609/10000000000) := imul_nn (2188350699/10000000000) (2692621609/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1715683163/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2194790409/10000000000) := imul_nn (1715683163/10000000000) (2194790409/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1996999039/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (506183939/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3166995703/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (4860563241/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (598441865668909289/12800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (749491447769852319/16000000000000000) := imul_nn (598441865668909289/12800000000000000) (749491447769852319/16000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (726377/262144) (749975/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (5767/2048) (11799/262144) (by norm_num) hx10
  have hc10r : (-9618358173/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4660373253/5000000000) := cos_encl2 _ (5767/2048) (isub (-9618358173/10000000000) (-4660373253/5000000000) (imul_py (-473717539/500000000) (-9464753899/10000000000) pt120.1 hd10.1 (by norm_num)) (imul_px (-144007393/10000000000) (144007393/10000000000) pt120.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (553960613/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3625917651/10000000000) := sin_encl2 _ (5767/2048) (iadd (553960613/2000000000) (3625917651/10000000000) (imul_nn (399529991/1250000000) (799870197/2500000000) pt120.2 hd10.1 (by norm_num)) (imul_nx (-426436863/10000000000) (426436863/10000000000) pt120.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-9618358173/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4660373253/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (553960613/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3625917651/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-3041593331/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-19940703/78125000) := imul_px (-3041593331/10000000000) (-19940703/78125000) hp10 hc10 (by norm_num)
  have hi10 : (189621963/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (286654093/2500000000) := imul_nn (189621963/2500000000) (286654093/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (-261148573/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1254714703/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3546239629/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (5433871427/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp67 rp68 h1 h2
  have hx11r : (3116064907000265483/64000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1561029822592320213/32000000000000000) := imul_nn (3116064907000265483/64000000000000000) (1561029822592320213/32000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (2467281/524288) (2516527/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4867/1024) (24623/524288) (by norm_num) hx11
  have hc11r : (-8051439/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (437278297/5000000000) := cos_encl2 _ (4867/1024) (isub (-8051439/1250000000) (437278297/5000000000) (imul_nn (101212263/2500000000) (40529603/1000000000) pt121.1 hd11.1 (by norm_num)) (imul_nx (-117315141/2500000000) (117315141/2500000000) pt121.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-5005408983/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9961729467/10000000000) := sin_encl2 _ (4867/1024) (iadd (-5005408983/5000000000) (-9961729467/10000000000) (imul_py (-9991783381/10000000000) (-2495191013/2500000000) pt121.2 hd11.1 (by norm_num)) (imul_px (-3806917/2000000000) (3806917/2000000000) pt121.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-8051439/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (437278297/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-5005408983/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9961729467/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1942081/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (131844421/5000000000) := imul_px (-1942081/1000000000) (131844421/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (-1509188203/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-646384831/2500000000) := imul_px (-1509188203/5000000000) (-646384831/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (-532007551/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (346639781/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1018525713/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (828220353/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp70 rp71 h1 h2
  have hx12r : (6458272382796576737/128000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1617674229012569343/32000000000000000) := imul_nn (6458272382796576737/128000000000000000) (1617674229012569343/32000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (99465/524288) (150391/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (61/256) (25463/524288) (by norm_num) hx12
  have hc12r : (9591356847/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (983208453/1000000000) := cos_encl2 _ (61/256) (isub (9591356847/10000000000) (983208453/1000000000) (imul_nn (9705990463/10000000000) (4858725457/5000000000) pt122.1 hd12.1 (by norm_num)) (imul_px (-7164601/625000000) (7164601/625000000) pt122.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (942799261/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (708068391/2500000000) := sin_encl2 _ (61/256) (iadd (942799261/5000000000) (708068391/2500000000) (imul_nn (471508839/2000000000) (2360327891/10000000000) pt122.2 hd12.1 (by norm_num)) (imul_px (-471945673/10000000000) (471945673/10000000000) pt122.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (9591356847/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (983208453/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (942799261/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (708068391/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (2370502167/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (2838280033/10000000000) := imul_nn (2370502167/10000000000) (2838280033/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (3640823/78125000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (163521489/2000000000) := imul_nn (3640823/78125000) (163521489/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (261297413/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (5611398281/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1135032049/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (363992439/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13r : (6666303380040096801/128000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (166978203170804193/3200000000000000) := imul_nn (6666303380040096801/128000000000000000) (166978203170804193/3200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (475793/262144) (502127/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (955/512) (13167/262144) (by norm_num) hx13
  have hc13r : (-1691343491/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1208847433/5000000000) := cos_encl2 _ (955/512) (isub (-1691343491/5000000000) (-1208847433/5000000000) (imul_py (-725505319/2500000000) (-724590143/2500000000) pt123.1 hd13.1 (by norm_num)) (imul_px (-240332853/5000000000) (240332853/5000000000) pt123.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (1176477399/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9715416801/10000000000) := sin_encl2 _ (955/512) (iadd (1176477399/1250000000) (9715416801/10000000000) (imul_nn (4778791131/5000000000) (9569653731/10000000000) pt123.2 hd13.1 (by norm_num)) (imul_nx (-14576307/1000000000) (14576307/1000000000) pt123.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1691343491/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1208847433/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (1176477399/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (9715416801/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-93818907/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-571226197/10000000000) := imul_px (-93818907/1000000000) (-571226197/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (2223720521/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (2694573249/10000000000) := imul_nn (2223720521/10000000000) (2694573249/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (73659599/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1260043021/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6763848717/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (368574507/312500000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp76 rp77 h1 h2
  have hx14r : (85736374995845221/1600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (214753290197514369/4000000000000000) := imul_nn (85736374995845221/1600000000000000) (214753290197514369/4000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 8 (3480577/1048576) (3589119/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (863/256) (54271/1048576) (by norm_num) hx14
  have hc14r : (-9855542701/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2401753719/2500000000) := cos_encl2 _ (863/256) (isub (-9855542701/10000000000) (-2401753719/2500000000) (imul_py (-9737800127/10000000000) (-194495149/200000000) pt124.1 hd14.1 (by norm_num)) (imul_nx (-58871287/5000000000) (58871287/5000000000) pt124.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2778915243/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-353574471/2000000000) := sin_encl2 _ (863/256) (iadd (-2778915243/10000000000) (-353574471/2000000000) (imul_py (-142182331/625000000) (-1135935151/5000000000) pt124.2 hd14.1 (by norm_num)) (imul_nx (-503997947/10000000000) (503997947/10000000000) pt124.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-9855542701/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2401753719/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2778915243/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-353574471/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-1317003001/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2177164221/10000000000) := imul_px (-1317003001/5000000000) (-2177164221/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-37134837/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-641023/16000000) := imul_px (-37134837/500000000) (-641023/16000000) hp14 hs14 (by norm_num)
  have hS14 : (-2265708007/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (2863007863/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (6021151977/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (11393744849/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-357875983/2500000000) (283213501/2500000000) hM hS14 (by norm_num)
  have e2 := imul_nn (61128804641/5000000000) (57947874193/2500000000) hT hI14 (by norm_num)
  have e3 := icmul (-9219021007/2500000000) (-15240149547/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (41975010661/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (101222025841/5000000000) := iadd (41975010661/5000000000) (101222025841/5000000000) (iadd (2416522107/200000000) (29115543847/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-11523249317/2500000000) (58244316213/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-227874897/400000000) (-2634253989/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-259943859/250000000) (-4487161/8000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (-37849792029/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (37169471499/5000000000) := isub (-37849792029/10000000000) (37169471499/5000000000) (isub (-43458743279/10000000000) (31970594319/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (476254673/5000000000) (1317003001/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-3021847361/2000000000) (-8134857309/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-14156727459/10000000000) (-1704463577/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-13396389901/2500000000) (-44206639143/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (87639863/5000000000) (37134837/1000000000) hM hi14 (by norm_num)
  have hYI := isub (-26978453987/5000000000) (-44381918869/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-424089/1024) (-2062495422363/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (651/256) hT h2s (by norm_num)
  have g1 := imul_nx (898078247909/10000000000) (545436021183/5000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-1888654601/10000000000) (0) hwi hi14 (by norm_num)
  have hZ := iadd (224047398327/2500000000) (545436021183/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-6698194951/10000000000) (0) hwi hr14 (by norm_num)
  have g4 := imul_nx (165263375391/10000000000) (153793709849/5000000000) hw hi14 (by norm_num)
  have hZI := isub (-314285614649/10000000000) (-165263375391/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4634670517/500000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (216015701379/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-8764790151/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (50166843209/5000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4634670517/500000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 14 σ t (1/2) (9/16) (651/32) (2241951/8388608) (4634670517/500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1297/64) ≤ t) (h4 : t ≤ (651/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1297/64) ≤ t ∧ t ≤ (651/32) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp78 rp79 h1 h2
  have hx2r : (449505946592520579/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (225619407272551467/16000000000000000) := imul_nn (449505946592520579/32000000000000000) (225619407272551467/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (776307/524288) (804749/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (193/128) (14221/524288) (by norm_num) hx2
  have hc2r : (179242081/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (900128147/10000000000) := cos_encl2 _ (193/128) (isub (179242081/5000000000) (900128147/10000000000) (imul_nn (314595191/5000000000) (629421927/10000000000) pt125.1 hd2.1 (by norm_num)) (imul_px (-13535311/500000000) (13535311/500000000) pt125.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4979713837/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (249931111/250000000) := sin_encl2 _ (193/128) (iadd (4979713837/5000000000) (249931111/250000000) (imul_nn (997650037/1000000000) (311880367/312500000) pt125.2 hd2.1 (by norm_num)) (imul_px (-2134087/1250000000) (2134087/1250000000) pt125.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (179242081/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (900128147/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4979713837/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (249931111/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (232448163/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (15237547/250000000) := imul_nn (232448163/10000000000) (15237547/250000000) hp2 hc2 (by norm_num)
  have hi2 : (6457888293/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (6769413111/10000000000) := imul_nn (6457888293/10000000000) (6769413111/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (10232448163/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (265237547/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (6457888293/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (6769413111/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp80 rp81 h1 h2
  have hx3r : (712450069200664933/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (715196599923518349/32000000000000000) := imul_nn (712450069200664933/32000000000000000) (715196599923518349/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3580369/1048576) (3670575/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (7081/2048) (45103/1048576) (by norm_num) hx3
  have hc3r : (-9638730229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9362652939/10000000000) := cos_encl2 _ (7081/2048) (isub (-9638730229/10000000000) (-9362652939/10000000000) (imul_py (-4752544043/5000000000) (-4748147541/5000000000) pt126.1 hd3.1 (by norm_num)) (imul_nx (-133642143/10000000000) (133642143/10000000000) pt126.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1757911949/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2695254087/10000000000) := sin_encl2 _ (7081/2048) (iadd (-1757911949/5000000000) (-2695254087/10000000000) (imul_py (-31069761/100000000) (-620820377/2000000000) pt126.2 hd3.1 (by norm_num)) (imul_nx (-204423899/5000000000) (204423899/5000000000) pt126.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9638730229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9362652939/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1757911949/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2695254087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-162363827/312500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4711920861/10000000000) := imul_px (-162363827/312500000) (-4711920861/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1895162901/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1356434339/10000000000) := imul_px (-1895162901/10000000000) (-1356434339/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (5036805699/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5897581019/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (285170337/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1353244693/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp82 rp83 h1 h2
  have hx4r : (899011893185644263/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (45123881454481389/1600000000000000) := imul_nn (899011893185644263/32000000000000000) (45123881454481389/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (3105229/1048576) (3218995/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (193/64) (56883/1048576) (by norm_num) hx4
  have hc4r : (-4994459891/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-983801387/1000000000) := cos_encl2 _ (193/64) (isub (-4994459891/5000000000) (-983801387/1000000000) (imul_py (-1240095701/1250000000) (-2476542011/2500000000) pt127.1 hd4.1 (by norm_num)) (imul_px (-34077087/5000000000) (34077087/5000000000) pt127.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (71631891/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (448632013/2500000000) := sin_encl2 _ (193/64) (iadd (71631891/1000000000) (448632013/2500000000) (imul_nn (156812397/1250000000) (628173893/5000000000) pt127.2 hd4.1 (by norm_num)) (imul_nx (-269090133/5000000000) (269090133/5000000000) pt127.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4994459891/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-983801387/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (71631891/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (448632013/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-4579941431/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-4136373893/10000000000) := imul_px (-4579941431/10000000000) (-4136373893/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (301174899/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (822795013/10000000000) := imul_nn (301174899/10000000000) (822795013/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (114216067/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (880603563/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (4863900291/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1247154757/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp84 rp85 h1 h2
  have hx5r : (2087440972425817599/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (104774408099517849/3200000000000000) := imul_nn (2087440972425817599/64000000000000000) (104774408099517849/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1258589/1048576) (1390499/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2587/2048) (65955/1048576) (by norm_num) hx5
  have hc5r : (1211191531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3627313219/10000000000) := cos_encl2 _ (2587/2048) (isub (1211191531/5000000000) (3627313219/10000000000) (imul_nn (755463333/2500000000) (3027842949/10000000000) pt128.1 hd5.1 (by norm_num)) (imul_px (-59947027/1000000000) (59947027/1000000000) pt128.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9321287823/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9721041199/10000000000) := sin_encl2 _ (2587/2048) (iadd (9321287823/10000000000) (9721041199/10000000000) (imul_nn (4755868951/5000000000) (119132389/125000000) pt128.2 hd5.1 (by norm_num)) (imul_px (-190450079/10000000000) (190450079/10000000000) pt128.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1211191531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3627313219/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9321287823/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9721041199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (442951737/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (366736871/2500000000) := imul_nn (442951737/5000000000) (366736871/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (1704470569/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (982838817/2500000000) := imul_nn (1704470569/5000000000) (982838817/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (671383871/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (322815461/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8272841429/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (10167129053/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp86 rp87 h1 h2
  have hx6r : (2323912031587575937/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (233287082893608639/6400000000000000) := imul_nn (2323912031587575937/64000000000000000) (233287082893608639/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (641623/131072) (660009/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (10169/2048) (9193/131072) (by norm_num) hx6
  have hc6r : (1817336449/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (636319427/2000000000) := cos_encl2 _ (10169/2048) (isub (1817336449/10000000000) (636319427/2000000000) (imul_nn (2496389161/10000000000) (2502544423/10000000000) pt129.1 hd6.1 (by norm_num)) (imul_nx (-84881589/1250000000) (84881589/1250000000) pt129.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9857322061/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9482466653/10000000000) := sin_encl2 _ (10169/2048) (iadd (-9857322061/10000000000) (-9482466653/10000000000) (imul_py (-4840900521/5000000000) (-1207248459/1250000000) pt129.2 hd6.1 (by norm_num)) (imul_px (-175521019/10000000000) (175521019/10000000000) pt129.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1817336449/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (636319427/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9857322061/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9482466653/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (593049031/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1161275589/10000000000) := imul_nn (593049031/10000000000) (1161275589/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3597899733/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1547200483/5000000000) := imul_px (-3597899733/10000000000) (-1547200483/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1935816773/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4389430199/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (18261491/39062500) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (7072728087/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp88 rp89 h1 h2
  have hx7r : (2523845463323529563/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (316696876758897201/8000000000000000) := imul_nn (2523845463323529563/64000000000000000) (316696876758897201/8000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1820295/1048576) (1979769/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3711/2048) (79737/1048576) (by norm_num) hx7
  have hc7r : (-390905703/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1643507741/10000000000) := cos_encl2 _ (3711/2048) (isub (-390905703/1250000000) (-1643507741/10000000000) (imul_py (-238883007/1000000000) (-476384659/2000000000) pt130.1 hd7.1 (by norm_num)) (imul_px (-369207777/5000000000) (369207777/5000000000) pt130.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9500753727/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9892137671/10000000000) := sin_encl2 _ (3711/2048) (iadd (9500753727/10000000000) (9892137671/10000000000) (imul_nn (9682407841/10000000000) (9710483557/10000000000) pt130.2 hd7.1 (by norm_num)) (imul_nx (-90827057/5000000000) (90827057/5000000000) pt130.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-390905703/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1643507741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9500753727/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9892137671/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1046633341/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-243531561/5000000000) := imul_px (-1046633341/10000000000) (-243531561/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (563120777/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (827680517/2500000000) := imul_nn (563120777/2000000000) (827680517/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (111147929/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3902367077/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (7490545581/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2076690031/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp90 rp91 h1 h2
  have hx8r : (2697035679557534597/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1353716443634153277/32000000000000000) := imul_nn (2697035679557534597/64000000000000000) (1353716443634153277/32000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (1164461/262144) (1207123/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (579/128) (21331/262144) (by norm_num) hx8
  have hc8r : (-1338760893/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1072842671/10000000000) := cos_encl2 _ (579/128) (isub (-1338760893/5000000000) (-1072842671/10000000000) (imul_py (-1878291407/10000000000) (-37441461/200000000) pt131.1 hd8.1 (by norm_num)) (imul_nx (-799230379/10000000000) (799230379/10000000000) pt131.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2493714051/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1204582617/1250000000) := sin_encl2 _ (579/128) (iadd (-2493714051/2500000000) (-1204582617/1250000000) (imul_py (-1227752147/1250000000) (-2447374991/2500000000) pt131.2 hd8.1 (by norm_num)) (imul_nx (-38209757/2500000000) (38209757/2500000000) pt131.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1338760893/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1072842671/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2493714051/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1204582617/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-415637893/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-146242809/5000000000) := imul_px (-415637893/5000000000) (-146242809/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-3096839947/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-21017693/80000000) := imul_px (-3096839947/10000000000) (-21017693/80000000) hp8 hs8 (by norm_num)
  have hS8 : (28953823/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3609881459/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2196852817/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (775623853/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp92 rp93 h1 h2
  have hx9r : (712450069200965837/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1430393199846459261/32000000000000000) := imul_nn (712450069200965837/16000000000000000) (1430393199846459261/32000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (572341/1048576) (752715/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (647/1024) (90187/1048576) (by norm_num) hx9
  have hc9r : (1882901331/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8577437887/10000000000) := cos_encl2 _ (647/1024) (isub (1882901331/2500000000) (8577437887/10000000000) (imul_nn (8039598069/10000000000) (4034722571/5000000000) pt132.1 hd9.1 (by norm_num)) (imul_px (-101598549/2000000000) (101598549/2000000000) pt132.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (5190381427/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6600317637/10000000000) := sin_encl2 _ (647/1024) (iadd (5190381427/10000000000) (6600317637/10000000000) (imul_nn (5884426541/10000000000) (5906272523/10000000000) pt132.2 hd9.1 (by norm_num)) (imul_px (-347022557/5000000000) (347022557/5000000000) pt132.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1882901331/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (8577437887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (5190381427/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6600317637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (476898301/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (498455457/2000000000) := imul_nn (476898301/2500000000) (498455457/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (1314611681/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (958900661/5000000000) := imul_nn (1314611681/10000000000) (958900661/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (39310017/200000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (762769843/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1141663463/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2418509963/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp94 rp95 h1 h2
  have hx10r : (298645286561206367/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (749491447769852319/16000000000000000) := imul_nn (298645286561206367/6400000000000000) (749491447769852319/16000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2811257/1048576) (2999943/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (5675/2048) (94343/1048576) (by norm_num) hx10
  have hc10r : (-1929393867/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8957532309/10000000000) := cos_encl2 _ (5675/2048) (isub (-1929393867/2000000000) (-8957532309/10000000000) (imul_py (-1864222909/2000000000) (-9283387099/10000000000) pt133.1 hd10.1 (by norm_num)) (imul_px (-32585479/1000000000) (32585479/1000000000) pt133.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2768412639/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4460359509/10000000000) := sin_encl2 _ (5675/2048) (iadd (2768412639/10000000000) (4460359509/10000000000) (imul_nn (3607056581/10000000000) (3621715567/10000000000) pt133.2 hd10.1 (by norm_num)) (imul_nx (-419321971/5000000000) (419321971/5000000000) pt133.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-1929393867/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8957532309/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2768412639/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4460359509/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1320873153/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-531041029/2500000000) := imul_px (-1320873153/5000000000) (-531041029/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (656493617/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1221434199/10000000000) := imul_nn (656493617/10000000000) (1221434199/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-42265341/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (994498657/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1591202733/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (10895474051/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp96 rp97 h1 h2
  have hx11r : (1555035084409135949/32000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1561029822592320213/32000000000000000) := imul_nn (1555035084409135949/32000000000000000) (1561029822592320213/32000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (2418129/524288) (2516527/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4819/1024) (49199/524288) (by norm_num) hx11
  have hc11r : (-200344027/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (437657009/5000000000) := cos_encl2 _ (4819/1024) (isub (-200344027/2000000000) (437657009/5000000000) (imul_py (-31671253/5000000000) (-63063611/10000000000) pt134.1 hd11.1 (by norm_num)) (imul_nx (-938377629/10000000000) (938377629/10000000000) pt134.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-156339741/156250000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9949826833/10000000000) := sin_encl2 _ (4819/1024) (iadd (-156339741/156250000) (-9949826833/10000000000) (imul_py (-1999959877/2000000000) (-1244471359/1250000000) pt134.2 hd11.1 (by norm_num)) (imul_nx (-5944039/10000000000) (5944039/10000000000) pt134.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-200344027/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (437657009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-156339741/156250000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9949826833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-259993989/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (227185593/10000000000) := imul_px (-259993989/10000000000) (227185593/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-324620751/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-1111513659/5000000000) := imul_px (-324620751/1250000000) (-1111513659/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-187247889/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4205180221/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (941961231/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8672446733/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp98 rp99 h1 h2
  have hx12r : (3222923924773820711/64000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1617674229012569343/32000000000000000) := imul_nn (3222923924773820711/64000000000000000) (1617674229012569343/32000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (97201/1048576) (301135/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (389/2048) (101967/1048576) (by norm_num) hx12
  have hc12r : (9590125341/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (125046871/125000000) := cos_encl2 _ (389/2048) (isub (9590125341/10000000000) (125046871/125000000) (imul_nn (9773722027/10000000000) (4910076497/5000000000) pt135.1 hd12.1 (by norm_num)) (imul_px (-91798343/5000000000) (91798343/5000000000) pt135.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (184828521/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2842957727/10000000000) := sin_encl2 _ (389/2048) (iadd (184828521/2000000000) (2842957727/10000000000) (imul_nn (939543389/5000000000) (944006777/5000000000) pt135.2 hd12.1 (by norm_num)) (imul_px (-954944173/10000000000) (954944173/10000000000) pt135.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (9590125341/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (125046871/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (184828521/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2842957727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (2029250569/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (1236213983/5000000000) := imul_nn (2029250569/10000000000) (1236213983/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (48886663/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (702637353/10000000000) := imul_nn (48886663/2500000000) (702637353/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (273252781/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (6677608187/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (495423947/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4687542043/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp137 rp138 h1 h2
  have hx13r : (3326739316626396903/64000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (166978203170804193/3200000000000000) := imul_nn (3326739316626396903/64000000000000000) (166978203170804193/3200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (1797957/1048576) (2008251/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3717/2048) (105147/1048576) (by norm_num) hx13
  have hc13r : (-3390290883/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-716046443/5000000000) := cos_encl2 _ (3717/2048) (isub (-3390290883/10000000000) (-716046443/5000000000) (imul_py (-120863423/500000000) (-2405115309/10000000000) pt136.1 hd13.1 (by norm_num)) (imul_px (-973022423/10000000000) (973022423/10000000000) pt136.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (1176532997/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4972918683/5000000000) := sin_encl2 _ (3717/2048) (iadd (1176532997/1250000000) (4972918683/5000000000) (imul_nn (9654657973/10000000000) (9703443369/10000000000) pt136.2 hd13.1 (by norm_num)) (imul_nx (-242393997/10000000000) (242393997/10000000000) pt136.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3390290883/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-716046443/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (1176532997/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (4972918683/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-200255359/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-72060331/2500000000) := imul_px (-200255359/2500000000) (-72060331/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (1894432589/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (73434231/312500000) := imul_nn (1894432589/10000000000) (73434231/312500000) hp13 hs13 (by norm_num)
  have hS13 : (36498711/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (6389366863/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1171564833/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (5862489739/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-2795348003/10000000000) (-109496133/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (118712467843/10000000000) (29816256407/1250000000) hT hI13 (by norm_num)
  have e3 := icmul (-2603319667/2500000000) (-936784303/2500000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (26375960293/2500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (234673417911/10000000000) := iadd (26375960293/2500000000) (234673417911/10000000000) (iadd (724481999/62500000) (238420555123/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (73966919/125000000) (3249592053/250000000) hT hS13 (by norm_num)
  have f2 := imul_py (-2564839261/5000000000) (-2196684061/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (24627623657/10000000000) (954645003/312500000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-4486920503/2000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (22097147397/2000000000) := isub (-4486920503/2000000000) (22097147397/2000000000) (isub (8114037581/10000000000) (67556680321/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (844457/78125000) (350446879/10000000000) hM hr13 (by norm_num)
  have u2 := imul_nn (9597965109/2500000000) (47805684381/10000000000) hT hi13 (by norm_num)
  have hY := iadd (9624987733/2500000000) (2407806563/500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-16295779839/10000000000) (-5841390581/10000000000) hT hr13 (by norm_num)
  have v2 := imul_py (-514039617/5000000000) (-35520611/500000000) hM hi13 (by norm_num)
  have hYI := isub (-15585367619/10000000000) (-4813311347/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-424081/1024) (-2054532470703/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1297/512) (651/128) hT h2s (by norm_num)
  have g1 := imul_nx (118440231911/10000000000) (331736300391/10000000000) hw hr13 (by norm_num)
  have g2 := imul_nn (2399491277/5000000000) (1493927637/1250000000) hwi hi13 (by norm_num)
  have hZ := iadd (24647842893/2000000000) (343687721487/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-6365539/15625000) (-365086911/5000000000) hwi hr13 (by norm_num)
  have g4 := imul_py (-243297360287/2500000000) (-778434653531/10000000000) hw hi13 (by norm_num)
  have hZI := isub (774360708571/10000000000) (486229633663/5000000000) g3 g4 (by norm_num)
  have hPR2 : (41107885253/5000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (43525313773/2000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-15064096147/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (3891004189/312500000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (41107885253/5000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 13 σ t (9/16) (5/8) (651/32) (990985/4194304) (41107885253/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

end RB2_GX_c4
end EM

#print axioms EM.RB2_GX_c4.tile0
#print axioms EM.RB2_GX_c4.tile1
#print axioms EM.RB2_GX_c4.tile2
#print axioms EM.RB2_GX_c4.tile3
#print axioms EM.RB2_GX_c4.tile4
#print axioms EM.RB2_GX_c4.tile5
#print axioms EM.RB2_GX_c4.tile6
#print axioms EM.RB2_GX_c4.tile7
