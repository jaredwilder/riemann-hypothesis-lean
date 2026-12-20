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
namespace RB2_GX_c5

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

theorem pt0 : ((1169150393/10000000000) ≤ Real.cos (2977/2048) ∧ Real.cos (2977/2048) ≤ (584575197/5000000000)) ∧ ((9931419201/10000000000) ≤ Real.sin (2977/2048) ∧ Real.sin (2977/2048) ≤ (4965709601/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 6 8 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 5 8 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-9736688167/10000000000) ≤ Real.cos (6905/2048) ∧ Real.cos (6905/2048) ≤ (-4868344083/5000000000)) ∧ ((-227967181/1000000000) ≤ Real.sin (6905/2048) ∧ Real.sin (6905/2048) ≤ (-2279671809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 6 8 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 5 8 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-75989199/78125000) ≤ Real.cos (2977/1024) ∧ Real.cos (2977/1024) ≤ (-9726617471/10000000000)) ∧ ((580566133/2500000000) ≤ Real.sin (2977/1024) ∧ Real.sin (2977/1024) ≤ (2322264533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 6 8 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 5 8 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((4196875093/10000000000) ≤ Real.cos (1165/1024) ∧ Real.cos (1165/1024) ≤ (2098437547/5000000000)) ∧ ((9076686589/10000000000) ≤ Real.sin (1165/1024) ∧ Real.sin (1165/1024) ≤ (907668659/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 6 8 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 5 8 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((562836179/5000000000) ≤ Real.cos (4941/1024) ∧ Real.cos (4941/1024) ≤ (1125672359/10000000000)) ∧ ((-9936441101/10000000000) ≤ Real.sin (4941/1024) ∧ Real.sin (4941/1024) ≤ (-99364411/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 6 8 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 5 8 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-446205223/5000000000) ≤ Real.cos (425/256) ∧ Real.cos (425/256) ≤ (-178482089/2000000000)) ∧ ((9960100581/10000000000) ≤ Real.sin (425/256) ∧ Real.sin (425/256) ≤ (4980050291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 6 8 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 5 8 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1721763061/5000000000) ≤ Real.cos (8931/2048) ∧ Real.cos (8931/2048) ≤ (-3443526121/10000000000)) ∧ ((-146693811/156250000) ≤ Real.sin (8931/2048) ∧ Real.sin (8931/2048) ≤ (-9388403903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 6 8 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 5 8 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1792139677/2000000000) ≤ Real.cos (471/1024) ∧ Real.cos (471/1024) ≤ (4480349193/5000000000)) ∧ ((887826209/2000000000) ≤ Real.sin (471/1024) ∧ Real.sin (471/1024) ≤ (2219565523/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 6 8 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 5 8 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8523760133/10000000000) ≤ Real.cos (5307/2048) ∧ Real.cos (5307/2048) ≤ (-2130940033/2500000000)) ∧ ((2614646879/5000000000) ≤ Real.sin (5307/2048) ∧ Real.sin (5307/2048) ≤ (5229293759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 6 8 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 5 8 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1921436293/10000000000) ≤ Real.cos (9255/2048) ∧ Real.cos (9255/2048) ≤ (-480359073/2500000000)) ∧ ((-9813668151/10000000000) ≤ Real.sin (9255/2048) ∧ Real.sin (9255/2048) ≤ (-196273363/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 11 (by norm_num) (3/4) 6 8 (1388817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 5 8 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((4999952111/5000000000) ≤ Real.cos (12859/2048) ∧ Real.cos (12859/2048) ≤ (9999904223/10000000000)) ∧ ((-8753399/2000000000) ≤ Real.sin (12859/2048) ∧ Real.sin (12859/2048) ≤ (-21883497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 12 (by norm_num) (3/4) 6 8 (2602157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 5 8 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-109839049/2500000000) ≤ Real.cos (3307/2048) ∧ Real.cos (3307/2048) ≤ (-87871239/2000000000)) ∧ ((2497585911/2500000000) ≤ Real.sin (3307/2048) ∧ Real.sin (3307/2048) ≤ (1998068729/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (2450541/16777216) ≤ (((13:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 13 (by norm_num) (3/4) 6 8 (2450541/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1688401/8388608) :=
  rpow_hi 13 (by norm_num) (5/8) 5 8 (1688401/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((314710963/5000000000) ≤ Real.cos (193/128) ∧ Real.cos (193/128) ≤ (629421927/10000000000)) ∧ ((9980171743/10000000000) ≤ Real.sin (193/128) ∧ Real.sin (193/128) ≤ (311880367/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 11 16 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 10 16 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-4752544043/5000000000) ≤ Real.cos (7081/2048) ∧ Real.cos (7081/2048) ≤ (-1901017617/2000000000)) ∧ ((-31069761/100000000) ≤ Real.sin (7081/2048) ∧ Real.sin (7081/2048) ≤ (-3106976099/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 11 16 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 10 16 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-1240095701/1250000000) ≤ Real.cos (193/64) ∧ Real.cos (193/64) ≤ (-9920765607/10000000000)) ∧ ((251269557/2000000000) ≤ Real.sin (193/64) ∧ Real.sin (193/64) ≤ (628173893/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 11 16 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 10 16 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((756960737/2500000000) ≤ Real.cos (2587/2048) ∧ Real.cos (2587/2048) ≤ (3027842949/10000000000)) ∧ ((9530591119/10000000000) ≤ Real.sin (2587/2048) ∧ Real.sin (2587/2048) ≤ (119132389/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 11 16 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 10 16 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((1251272211/5000000000) ≤ Real.cos (10169/2048) ∧ Real.cos (10169/2048) ≤ (2502544423/10000000000)) ∧ ((-4840900521/5000000000) ≤ Real.sin (10169/2048) ∧ Real.sin (10169/2048) ≤ (-9681801041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 11 16 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 10 16 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-238883007/1000000000) ≤ Real.cos (3711/2048) ∧ Real.cos (3711/2048) ≤ (-2388830069/10000000000)) ∧ ((2427620889/2500000000) ≤ Real.sin (3711/2048) ∧ Real.sin (3711/2048) ≤ (9710483557/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 11 16 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 10 16 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-1878291407/10000000000) ≤ Real.cos (579/128) ∧ Real.cos (579/128) ≤ (-939145703/5000000000)) ∧ ((-1227752147/1250000000) ≤ Real.sin (579/128) ∧ Real.sin (579/128) ≤ (-392880687/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 11 16 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 10 16 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((8069445141/10000000000) ≤ Real.cos (647/1024) ∧ Real.cos (647/1024) ≤ (4034722571/5000000000)) ∧ ((2953136261/5000000000) ≤ Real.sin (647/1024) ∧ Real.sin (647/1024) ≤ (5906272523/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 11 16 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 10 16 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-1864222909/2000000000) ≤ Real.cos (5675/2048) ∧ Real.cos (5675/2048) ≤ (-582569659/625000000)) ∧ ((1810857783/5000000000) ≤ Real.sin (5675/2048) ∧ Real.sin (5675/2048) ≤ (3621715567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 11 16 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 10 16 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-31671253/5000000000) ≤ Real.cos (4819/1024) ∧ Real.cos (4819/1024) ≤ (-12668501/2000000000)) ∧ ((-1999959877/2000000000) ≤ Real.sin (4819/1024) ∧ Real.sin (4819/1024) ≤ (-1249974923/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (11/16) 11 16 (1613363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 10 16 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 12 16 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 11 16 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 12 16 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 11 16 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 12 16 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 11 16 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 12 16 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 11 16 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 12 16 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 11 16 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 12 16 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 11 16 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 12 16 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 11 16 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 12 16 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 11 16 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 12 16 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((10:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (1722623/8388608) :=
  rpow_hi 10 (by norm_num) (11/16) 11 16 (1722623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((56136489/2500000000) ≤ Real.cos (3171/2048) ∧ Real.cos (3171/2048) ≤ (224545957/10000000000)) ∧ ((9997478637/10000000000) ≤ Real.sin (3171/2048) ∧ Real.sin (3171/2048) ≤ (4998739319/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 9 16 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 8 16 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-4642618089/5000000000) ≤ Real.cos (7213/2048) ∧ Real.cos (7213/2048) ≤ (-9285236177/10000000000)) ∧ ((-3712733377/10000000000) ≤ Real.sin (7213/2048) ∧ Real.sin (7213/2048) ≤ (-58011459/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 9 16 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 8 16 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-9989915823/10000000000) ≤ Real.cos (3171/1024) ∧ Real.cos (3171/1024) ≤ (-4994957911/5000000000)) ∧ ((11224467/250000000) ≤ Real.sin (3171/1024) ∧ Real.sin (3171/1024) ≤ (448978681/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 9 16 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 8 16 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((2117590249/10000000000) ≤ Real.cos (695/512) ∧ Real.cos (695/512) ≤ (8470361/40000000)) ∧ ((9773219097/10000000000) ≤ Real.sin (695/512) ∧ Real.sin (695/512) ≤ (4886609549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 9 16 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 8 16 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((1751650519/5000000000) ≤ Real.cos (649/128) ∧ Real.cos (649/128) ≤ (3503301039/10000000000)) ∧ ((-9366262961/10000000000) ≤ Real.sin (649/128) ∧ Real.sin (649/128) ≤ (-117078287/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 9 16 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 8 16 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-695152457/2000000000) ≤ Real.cos (493/256) ∧ Real.cos (493/256) ≤ (-868940571/2500000000)) ∧ ((2344129323/2500000000) ≤ Real.sin (493/256) ∧ Real.sin (493/256) ≤ (9376517293/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 9 16 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 8 16 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-336592499/5000000000) ≤ Real.cos (9513/2048) ∧ Real.cos (9513/2048) ≤ (-673184997/10000000000)) ∧ ((-9977315369/10000000000) ≤ Real.sin (9513/2048) ∧ Real.sin (9513/2048) ≤ (-1247164421/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 9 16 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 8 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((7246610659/10000000000) ≤ Real.cos (1557/2048) ∧ Real.cos (1557/2048) ≤ (362330533/500000000)) ∧ ((861381829/1250000000) ≤ Real.sin (1557/2048) ∧ Real.sin (1557/2048) ≤ (6891054633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 9 16 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 8 16 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-9723205283/10000000000) ≤ Real.cos (5951/2048) ∧ Real.cos (5951/2048) ≤ (-4861602641/5000000000)) ∧ ((233651001/1000000000) ≤ Real.sin (5951/2048) ∧ Real.sin (5951/2048) ≤ (2336510011/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 9 16 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 8 16 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((1338874379/10000000000) ≤ Real.cos (4963/1024) ∧ Real.cos (4963/1024) ≤ (66943719/500000000)) ∧ ((-9909965459/10000000000) ≤ Real.sin (4963/1024) ∧ Real.sin (4963/1024) ≤ (-4954982729/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 9 16 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 8 16 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((37770501/40000000) ≤ Real.cos (687/2048) ∧ Real.cos (687/2048) ≤ (9442625251/10000000000)) ∧ ((658386767/2000000000) ≤ Real.sin (687/2048) ∧ Real.sin (687/2048) ≤ (822983459/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 9 16 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 8 16 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-1921898021/5000000000) ≤ Real.cos (4025/2048) ∧ Real.cos (4025/2048) ≤ (-3843796041/10000000000)) ∧ ((1846350259/2000000000) ≤ Real.sin (4025/2048) ∧ Real.sin (4025/2048) ≤ (72123057/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 9 16 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 8 16 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-9450604927/10000000000) ≤ Real.cos (1779/512) ∧ Real.cos (1779/512) ≤ (-4725302463/5000000000)) ∧ ((-1634477479/5000000000) ≤ Real.sin (1779/512) ∧ Real.sin (1779/512) ≤ (-3268954957/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 9 16 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 8 16 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((332460623/2000000000) ≤ Real.cos (9993/2048) ∧ Real.cos (9993/2048) ≤ (415575779/2500000000)) ∧ ((-4930434777/5000000000) ≤ Real.sin (9993/2048) ∧ Real.sin (9993/2048) ≤ (-9860869553/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 9 16 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 8 16 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((2489920907/2500000000) ≤ Real.cos (3171/512) ∧ Real.cos (3171/512) ≤ (9959683629/10000000000)) ∧ ((-448525923/5000000000) ≤ Real.sin (3171/512) ∧ Real.sin (3171/512) ≤ (-179410369/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 9 16 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 8 16 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-1954899/400000000) ≤ Real.cos (3227/2048) ∧ Real.cos (3227/2048) ≤ (-24436237/5000000000)) ∧ ((9999880573/10000000000) ≤ Real.sin (3227/2048) ∧ Real.sin (3227/2048) ≤ (4999940287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-9117183343/10000000000) ≤ Real.cos (7301/2048) ∧ Real.cos (7301/2048) ≤ (-4558591671/5000000000)) ∧ ((-4108158701/10000000000) ≤ Real.sin (7301/2048) ∧ Real.sin (7301/2048) ≤ (-41081587/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((-9999568831/10000000000) ≤ Real.cos (6453/2048) ∧ Real.cos (6453/2048) ≤ (-999956883/1000000000)) ∧ ((-11607649/1250000000) ≤ Real.sin (6453/2048) ∧ Real.sin (6453/2048) ≤ (-92861191/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((299639911/2000000000) ≤ Real.cos (2909/2048) ∧ Real.cos (2909/2048) ≤ (374549889/2500000000)) ∧ ((2471783239/2500000000) ≤ Real.sin (2909/2048) ∧ Real.sin (2909/2048) ≤ (9887132957/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((4148225181/10000000000) ≤ Real.cos (10527/2048) ∧ Real.cos (10527/2048) ≤ (2074112591/5000000000)) ∧ ((-284344483/312500000) ≤ Real.sin (10527/2048) ∧ Real.sin (10527/2048) ≤ (-1819804691/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-4179220133/10000000000) ≤ Real.cos (1025/512) ∧ Real.cos (1025/512) ≤ (-1044805033/2500000000)) ∧ ((4542414531/5000000000) ≤ Real.sin (1025/512) ∧ Real.sin (1025/512) ≤ (9084829063/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((2834609/200000000) ≤ Real.cos (605/128) ∧ Real.cos (605/128) ≤ (141730451/10000000000)) ∧ ((-4999497787/5000000000) ≤ Real.sin (605/128) ∧ Real.sin (605/128) ≤ (-9998995573/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 17 32 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 16 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((6628396741/10000000000) ≤ Real.cos (1733/2048) ∧ Real.cos (1733/2048) ≤ (3314198371/5000000000)) ∧ ((7487613547/10000000000) ≤ Real.sin (1733/2048) ∧ Real.sin (1733/2048) ≤ (1871903387/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 17 32 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 16 32 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((-9893627831/10000000000) ≤ Real.cos (6135/2048) ∧ Real.cos (6135/2048) ≤ (-989362783/1000000000)) ∧ ((1454691843/10000000000) ≤ Real.sin (6135/2048) ∧ Real.sin (6135/2048) ≤ (363672961/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 17 32 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 16 32 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((452138779/2000000000) ≤ Real.cos (5059/1024) ∧ Real.cos (5059/1024) ≤ (282586737/1250000000)) ∧ ((-4870556003/5000000000) ≤ Real.sin (5059/1024) ∧ Real.sin (5059/1024) ≤ (-1948222401/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp157 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 17 32 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 16 32 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((1134839511/1250000000) ≤ Real.cos (443/1024) ∧ Real.cos (443/1024) ≤ (9078716089/10000000000)) ∧ ((4192483057/10000000000) ≤ Real.sin (443/1024) ∧ Real.sin (443/1024) ≤ (2096241529/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 17 32 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 16 32 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((-4747089883/10000000000) ≤ Real.cos (2115/1024) ∧ Real.cos (2115/1024) ≤ (-2373544941/5000000000)) ∧ ((8801428159/10000000000) ≤ Real.sin (2115/1024) ∧ Real.sin (2115/1024) ≤ (27504463/31250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 17 32 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 16 32 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((-4532147841/5000000000) ≤ Real.cos (7327/2048) ∧ Real.cos (7327/2048) ≤ (-9064295681/10000000000)) ∧ ((-422357003/1000000000) ≤ Real.sin (7327/2048) ∧ Real.sin (7327/2048) ≤ (-4223570029/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 17 32 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 16 32 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 18 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 17 32 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 18 32 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 17 32 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 18 32 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 17 32 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 18 32 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 17 32 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 18 32 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 17 32 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 18 32 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 17 32 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 10 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 9 16 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 10 16 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 9 16 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 10 16 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 9 16 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 10 16 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 9 16 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 10 16 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 9 16 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 10 16 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 9 16 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 10 16 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 9 16 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (323/16) ≤ t) (h4 : t ≤ (1297/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (323/16) ≤ t ∧ t ≤ (1297/64) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (111943269660280761/8000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (449505946593700849/32000000000000000) := imul_nn (111943269660280761/8000000000000000) (449505946593700849/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1495829/1048576) (1552619/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2977/2048) (28395/1048576) (by norm_num) hx2
  have hc2r : (449891519/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1438089077/10000000000) := cos_encl2 _ (2977/2048) (isub (449891519/5000000000) (1438089077/10000000000) (imul_nn (1168721721/10000000000) (584575197/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-268938683/10000000000) (268938683/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4948058861/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9963079307/10000000000) := sin_encl2 _ (2977/2048) (iadd (4948058861/5000000000) (9963079307/10000000000) (imul_nn (9927777827/10000000000) (4965709601/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-6332021/2000000000) (6332021/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (449891519/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1438089077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4948058861/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9963079307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (535014071/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1165607/12500000) := imul_nn (535014071/10000000000) (1165607/12500000) hp2 hc2 (by norm_num)
  have hi2 : (1176853087/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3230129527/5000000000) := imul_nn (1176853087/2000000000) (3230129527/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (10535014071/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (13665607/12500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1176853087/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3230129527/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (177425884619749247/8000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1424900138403691703/64000000000000000) := imul_nn (177425884619749247/8000000000000000) (1424900138403691703/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3490343/1048576) (3580377/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (6905/2048) (45017/1048576) (by norm_num) hx3
  have hc3r : (-9834558027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-962984537/1000000000) := cos_encl2 _ (6905/2048) (isub (-9834558027/10000000000) (-962984537/1000000000) (imul_py (-9736688167/10000000000) (-972771523/1000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-4893493/500000000) (4893493/500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2697682991/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-74382391/400000000) := sin_encl2 _ (6905/2048) (iadd (-2697682991/10000000000) (-74382391/400000000) (imul_py (-227967181/1000000000) (-569392739/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-418011181/10000000000) (418011181/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9834558027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-962984537/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2697682991/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-74382391/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-309338649/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4224528409/10000000000) := imul_px (-309338649/625000000) (-4224528409/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1357657533/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-407886253/5000000000) := imul_px (-1357657533/10000000000) (-407886253/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (5585595687/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6707957191/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2263303951/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1411121637/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (223886539320711717/8000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (89901189318682583/3200000000000000) := imul_nn (223886539320711717/8000000000000000) (89901189318682583/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1495829/524288) (1552619/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2977/1024) (28395/524288) (by norm_num) hx4
  have hc4r : (-9852389379/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9586580433/10000000000) := cos_encl2 _ (2977/1024) (isub (-9852389379/10000000000) (-9586580433/10000000000) (imul_py (-75989199/78125000) (-485617617/500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-125771907/10000000000) (125771907/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (358414641/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2849050009/10000000000) := sin_encl2 _ (2977/1024) (iadd (358414641/2000000000) (2849050009/10000000000) (imul_nn (2318858681/10000000000) (2322264533/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-131696369/2500000000) (131696369/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-9852389379/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9586580433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (358414641/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2849050009/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-828484197/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-3389366529/10000000000) := imul_px (-828484197/2000000000) (-3389366529/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (633593279/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (299469603/2500000000) := imul_nn (633593279/10000000000) (299469603/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (721587351/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1659295331/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5160201181/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (42764781/62500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (519848445715912941/16000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (208744097242818203/6400000000000000) := imul_nn (519848445715912941/16000000000000000) (208744097242818203/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1126797/1048576) (1259123/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1165/1024) (66163/1048576) (by norm_num) hx5
  have hc5r : (1807900061/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2384797723/5000000000) := cos_encl2 _ (1165/1024) (isub (1807900061/5000000000) (2384797723/5000000000) (imul_nn (2094260237/5000000000) (2098437547/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-17897511/312500000) (17897511/312500000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (274806363/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9341500821/10000000000) := sin_encl2 _ (1165/1024) (iadd (274806363/312500000) (9341500821/10000000000) (imul_nn (9058617847/10000000000) (907668659/1000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-264814231/10000000000) (264814231/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1807900061/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2384797723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (274806363/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9341500821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (270343959/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (436079319/2500000000) := imul_nn (270343959/2500000000) (436079319/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (164372449/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3416336133/10000000000) := imul_nn (164372449/625000000) (3416336133/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1262275269/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2531453969/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1558032073/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (10258701093/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (578738308560360083/16000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (464782406317988333/12800000000000000) := imul_nn (578738308560360083/16000000000000000) (464782406317988333/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (4986173/1048576) (5132995/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (4941/1024) (73411/1048576) (by norm_num) hx6
  have hc6r : (17090463/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (910662221/5000000000) := cos_encl2 _ (4941/1024) (isub (17090463/400000000) (910662221/5000000000) (imul_nn (561456829/5000000000) (1125672359/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-695652083/10000000000) (695652083/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-312976551/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9833281203/10000000000) := sin_encl2 _ (4941/1024) (iadd (-312976551/312500000) (-9833281203/10000000000) (imul_py (-9936441101/10000000000) (-4956044867/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-78808531/10000000000) (78808531/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (17090463/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (910662221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-312976551/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9833281203/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (22290003/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (594350971/10000000000) := imul_nn (22290003/2000000000) (594350971/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1634133163/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2564984561/10000000000) := imul_px (-1634133163/5000000000) (-2564984561/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2636000553/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5657258909/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4521894039/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1923429133/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (628528978144564417/16000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (630961365831474147/16000000000000000) := imul_nn (628528978144564417/16000000000000000) (630961365831474147/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (830443/524288) (910357/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (425/256) (39957/524288) (by norm_num) hx7
  have hc7r : (-51609029/312500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-130740287/10000000000) := cos_encl2 _ (425/256) (isub (-51609029/312500000) (-130740287/10000000000) (imul_py (-446205223/5000000000) (-889818769/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-379539241/5000000000) (379539241/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9863162841/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1253514113/1250000000) := sin_encl2 _ (425/256) (iadd (9863162841/10000000000) (1253514113/1250000000) (imul_nn (9931175163/10000000000) (4980050291/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-34006161/5000000000) (34006161/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-51609029/312500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-130740287/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9863162841/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1253514113/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-489428887/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-607597/200000000) := imul_px (-489428887/10000000000) (-607597/200000000) hp7 hc7 (by norm_num)
  have hi7 : (57297069/250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (185743303/625000000) := imul_nn (57297069/250000000) (185743303/625000000) hp7 hs7 (by norm_num)
  have hS7 : (1073285833/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5626879059/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6813776799/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (533280469/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (671659617962285023/16000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2697035679559902919/64000000000000000) := imul_nn (671659617962285023/16000000000000000) (2697035679559902919/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (4487487/1048576) (4657857/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8931/2048) (85185/1048576) (by norm_num) hx8
  have hc8r : (-4206228289/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-106778431/400000000) := cos_encl2 _ (8931/2048) (isub (-4206228289/10000000000) (-106778431/400000000) (imul_py (-1721763061/5000000000) (-1716081471/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-762702167/10000000000) (762702167/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-9668151651/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9077675671/10000000000) := sin_encl2 _ (8931/2048) (iadd (-9668151651/10000000000) (-9077675671/10000000000) (imul_py (-146693811/156250000) (-4678711709/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-279747747/10000000000) (279747747/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4206228289/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-106778431/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-9668151651/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9077675671/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-573365817/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-561184649/10000000000) := imul_px (-573365817/5000000000) (-561184649/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2635799719/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1908345043/10000000000) := imul_px (-2635799719/10000000000) (-1908345043/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (31245001/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (506569441/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (104449427/250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (8757264337/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (177425884619824183/4000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2849800276806232967/64000000000000000) := imul_nn (177425884619824183/4000000000000000) (2849800276806232967/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (392251/1048576) (572357/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (471/1024) (90053/1048576) (by norm_num) hx9
  have hc9r : (4273207567/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1868387287/2000000000) := cos_encl2 _ (471/1024) (isub (4273207567/5000000000) (1868387287/2000000000) (imul_nn (8927653183/10000000000) (4480349193/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-381238049/10000000000) (381238049/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (182660231/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2604343437/5000000000) := sin_encl2 _ (471/1024) (iadd (182660231/500000000) (2604343437/5000000000) (imul_nn (4319102/9765625) (2219565523/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-192388957/2500000000) (192388957/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4273207567/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1868387287/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (182660231/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2604343437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1644756971/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1183056909/5000000000) := imul_nn (1644756971/10000000000) (1183056909/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (703058963/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1319249609/10000000000) := imul_nn (703058963/10000000000) (1319249609/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2644597003/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1857952057/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (4881036043/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (5038256973/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (74373498503677453/1600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1493226432807217293/32000000000000000) := imul_nn (74373498503677453/1600000000000000) (1493226432807217293/32000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2622629/1048576) (2811739/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (5307/2048) (94555/1048576) (by norm_num) hx10
  have hc10r : (-8995309999/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8017554907/10000000000) := cos_encl2 _ (5307/2048) (isub (-8995309999/10000000000) (-8017554907/10000000000) (imul_py (-8523760133/10000000000) (-8489104773/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-235774933/5000000000) (235774933/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (443940553/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5997921059/10000000000) := sin_encl2 _ (5307/2048) (iadd (443940553/1000000000) (5997921059/10000000000) (imul_nn (520803283/1000000000) (5229293759/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-7686273/100000000) (7686273/100000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-8995309999/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8017554907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (443940553/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5997921059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1066562647/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1425743953/10000000000) := imul_px (-1066562647/5000000000) (-1425743953/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (789449609/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (88895749/625000000) := imul_nn (789449609/10000000000) (88895749/625000000) hp10 hs10 (by norm_num)
  have hS10 : (511471709/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (240242571/400000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1417621413/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1149884593/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (387260086556785591/8000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (3110070168820644111/64000000000000000) := imul_nn (387260086556785591/8000000000000000) (3110070168820644111/64000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (4640167/1048576) (4836953/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (9255/2048) (98393/1048576) (by norm_num) hx11
  have hc11r : (-1421150319/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-496056419/5000000000) := cos_encl2 _ (9255/2048) (isub (-1421150319/5000000000) (-496056419/5000000000) (imul_py (-1921436293/10000000000) (-1912977183/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_nx (-184172869/2000000000) (184172869/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-999396589/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4795082907/5000000000) := sin_encl2 _ (9255/2048) (iadd (-999396589/1000000000) (-4795082907/5000000000) (imul_py (-9813668151/10000000000) (-9770463553/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-180297739/10000000000) (180297739/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1421150319/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-496056419/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-999396589/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4795082907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-158759557/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-16425409/1000000000) := imul_px (-158759557/2500000000) (-16425409/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (-223289201/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-198468347/1250000000) := imul_px (-223289201/1000000000) (-198468347/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (-123566519/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1168362037/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1718796821/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4955549577/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (802624847881221349/16000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3222923924776194221/64000000000000000) := imul_nn (802624847881221349/16000000000000000) (3222923924776194221/64000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 7 (3241001/524288) (3342807/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (12859/2048) (50903/524288) (by norm_num) hx12
  have hc12r : (994852323/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10004153551/10000000000) := cos_encl2 _ (12859/2048) (isub (994852323/1000000000) (10004153551/10000000000) (imul_nn (4976386279/5000000000) (9999904223/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-265583/625000000) (265583/625000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1014655371/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (463663833/5000000000) := sin_encl2 _ (12859/2048) (iadd (-1014655371/10000000000) (463663833/5000000000) (imul_py (-8753399/2000000000) (-4356071/1000000000) pt30.2 hd12.1 (by norm_num)) (imul_px (-121361047/1250000000) (121361047/1250000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (994852323/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (10004153551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1014655371/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (463663833/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (385755589/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (2116861059/10000000000) := imul_nn (385755589/2500000000) (2116861059/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-53674817/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (98110441/5000000000) := imul_px (-53674817/2500000000) (98110441/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (1419455837/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1989667811/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1611447187/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2526830009/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2450541/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (828478642459773477/16000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (332673931662877171/6400000000000000) := imul_nn (828478642459773477/16000000000000000) (332673931662877171/6400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (1587991/1048576) (1798377/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3307/2048) (105193/1048576) (by norm_num) hx13
  have hc13r : (-90099131/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (282542281/5000000000) := cos_encl2 _ (3307/2048) (isub (-90099131/625000000) (282542281/5000000000) (imul_py (-109839049/2500000000) (-218572669/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-10022299/100000000) (10022299/100000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (9895995707/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (10034419799/10000000000) := sin_encl2 _ (3307/2048) (iadd (9895995707/10000000000) (10034419799/10000000000) (imul_nn (9940071861/10000000000) (1998068729/2000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-22038077/5000000000) (22038077/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-90099131/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (282542281/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (9895995707/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (10034419799/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-290152479/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (113736313/10000000000) := imul_px (-290152479/10000000000) (113736313/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (1445445013/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (252457327/1250000000) := imul_nn (1445445013/10000000000) (252457327/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (564651679/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (8072407557/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4668339387/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3031744663/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-1513576417/5000000000) (-282325839/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (753936811/80000000) (49152160349/2000000000) hT hI13 (by norm_num)
  have e3 := icmul (-3771982227/10000000000) (1478572069/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (43721483157/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (9878281919/400000000) := iadd (43721483157/5000000000) (9878281919/400000000) (iadd (91214948541/10000000000) (122739237953/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (22797811539/10000000000) (81796192199/5000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-909523399/2000000000) (-583542423/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (18790785169/10000000000) (3281945251/1250000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-2290665623/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (4667163007/312500000) := isub (-2290665623/10000000000) (4667163007/312500000) (isub (4792979277/2000000000) (168140001393/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-21325559/5000000000) (5440359/500000000) hM hr13 (by norm_num)
  have u2 := imul_nn (29179921199/10000000000) (2046482207/500000000) hT hi13 (by norm_num)
  have hY := iadd (29137270081/10000000000) (1025961283/250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5880121333/10000000000) (2304937469/10000000000) hT hr13 (by norm_num)
  have v2 := imul_py (-757371981/10000000000) (-361361253/10000000000) hM hi13 (by norm_num)
  have hYI := isub (-68984501/125000000) (61246189/200000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4109768066407/10000000000) (-104369/256) hm hsq (by norm_num)
  have hwi := imul_nn (323/64) (1297/128) hT h2s (by norm_num)
  have g1 := imul_nx (-11685746679/2500000000) (119245939259/10000000000) hw hr13 (by norm_num)
  have g2 := imul_nn (7294980299/10000000000) (2046482207/1000000000) hwi hi13 (by norm_num)
  have hZ := iadd (-39448006417/10000000000) (139710761329/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2940060667/10000000000) (230493747/2000000000) hwi hr13 (by norm_num)
  have g4 := imul_py (-830032848509/10000000000) (-589295510007/10000000000) hw hi13 (by norm_num)
  have hZI := isub (29317772467/500000000) (207796329311/2500000000) g3 g4 (by norm_num)
  have hPR2 : (66670868817/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (233283994739/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-63131571/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (19679588409/1250000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (66670868817/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 13 σ t (5/8) (3/4) (1297/64) (1688401/8388608) (66670868817/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (1297/64) ≤ t) (h4 : t ≤ (651/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1297/64) ≤ t ∧ t ≤ (651/32) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp37 rp38 h1 h2
  have hx2r : (449505946592520579/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (225619407272551467/16000000000000000) := imul_nn (449505946592520579/32000000000000000) (225619407272551467/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (776307/524288) (804749/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (193/128) (14221/524288) (by norm_num) hx2
  have hc2r : (179242081/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (900128147/10000000000) := cos_encl2 _ (193/128) (isub (179242081/5000000000) (900128147/10000000000) (imul_nn (314595191/5000000000) (629421927/10000000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-13535311/500000000) (13535311/500000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4979713837/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (249931111/250000000) := sin_encl2 _ (193/128) (iadd (4979713837/5000000000) (249931111/250000000) (imul_nn (997650037/1000000000) (311880367/312500000) pt36.2 hd2.1 (by norm_num)) (imul_px (-2134087/1250000000) (2134087/1250000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (179242081/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (900128147/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4979713837/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (249931111/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (222593127/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (583661019/10000000000) := imul_nn (222593127/10000000000) (583661019/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (6184095119/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (6482412407/10000000000) := imul_nn (6184095119/10000000000) (6482412407/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (10222593127/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (10583661019/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (6184095119/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (6482412407/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3r : (712450069200664933/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (715196599923518349/32000000000000000) := imul_nn (712450069200664933/32000000000000000) (715196599923518349/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3580369/1048576) (3670575/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (7081/2048) (45103/1048576) (by norm_num) hx3
  have hc3r : (-9638730229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9362652939/10000000000) := cos_encl2 _ (7081/2048) (isub (-9638730229/10000000000) (-9362652939/10000000000) (imul_py (-4752544043/5000000000) (-4748147541/5000000000) pt39.1 hd3.1 (by norm_num)) (imul_nx (-133642143/10000000000) (133642143/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1757911949/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2695254087/10000000000) := sin_encl2 _ (7081/2048) (iadd (-1757911949/5000000000) (-2695254087/10000000000) (imul_py (-31069761/100000000) (-620820377/2000000000) pt39.2 hd3.1 (by norm_num)) (imul_nx (-204423899/5000000000) (204423899/5000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9638730229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9362652939/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1757911949/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2695254087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4850864519/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-219962143/500000000) := imul_px (-4850864519/10000000000) (-219962143/500000000) hp3 hc3 (by norm_num)
  have hi3 : (-884700837/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-39575713/312500000) := imul_px (-884700837/5000000000) (-39575713/312500000) hp3 hs3 (by norm_num)
  have hS3 : (167866519/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6184418159/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (882938689/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5215989591/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4r : (899011893185644263/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (45123881454481389/1600000000000000) := imul_nn (899011893185644263/32000000000000000) (45123881454481389/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (3105229/1048576) (3218995/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (193/64) (56883/1048576) (by norm_num) hx4
  have hc4r : (-4994459891/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-983801387/1000000000) := cos_encl2 _ (193/64) (isub (-4994459891/5000000000) (-983801387/1000000000) (imul_py (-1240095701/1250000000) (-2476542011/2500000000) pt42.1 hd4.1 (by norm_num)) (imul_px (-34077087/5000000000) (34077087/5000000000) pt42.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (71631891/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (448632013/2500000000) := sin_encl2 _ (193/64) (iadd (71631891/1000000000) (448632013/2500000000) (imul_nn (156812397/1250000000) (628173893/5000000000) pt42.2 hd4.1 (by norm_num)) (imul_nx (-269090133/5000000000) (269090133/5000000000) pt42.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4994459891/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-983801387/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (71631891/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (448632013/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-4199824969/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-11853349/31250000) := imul_px (-4199824969/10000000000) (-11853349/31250000) hp4 hc4 (by norm_num)
  have hi4 : (276178607/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (377253191/5000000000) := imul_nn (276178607/10000000000) (377253191/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1171903639/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2391346479/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1172718013/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5970495973/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp46 rp47 h1 h2
  have hx5r : (2087440972425817599/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (104774408099517849/3200000000000000) := imul_nn (2087440972425817599/64000000000000000) (104774408099517849/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1258589/1048576) (1390499/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2587/2048) (65955/1048576) (by norm_num) hx5
  have hc5r : (1211191531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3627313219/10000000000) := cos_encl2 _ (2587/2048) (isub (1211191531/5000000000) (3627313219/10000000000) (imul_nn (755463333/2500000000) (3027842949/10000000000) pt45.1 hd5.1 (by norm_num)) (imul_px (-59947027/1000000000) (59947027/1000000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9321287823/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9721041199/10000000000) := sin_encl2 _ (2587/2048) (iadd (9321287823/10000000000) (9721041199/10000000000) (imul_nn (4755868951/5000000000) (119132389/125000000) pt45.2 hd5.1 (by norm_num)) (imul_px (-190450079/10000000000) (190450079/10000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1211191531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3627313219/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9321287823/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9721041199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (801125923/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1326566411/10000000000) := imul_nn (801125923/10000000000) (1326566411/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3082718599/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1777570057/5000000000) := imul_nn (3082718599/10000000000) (1777570057/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (986514781/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (371791289/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7773590651/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9525636087/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp49 rp50 h1 h2
  have hx6r : (2323912031587575937/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (233287082893608639/6400000000000000) := imul_nn (2323912031587575937/64000000000000000) (233287082893608639/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (641623/131072) (660009/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (10169/2048) (9193/131072) (by norm_num) hx6
  have hc6r : (1817336449/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (636319427/2000000000) := cos_encl2 _ (10169/2048) (isub (1817336449/10000000000) (636319427/2000000000) (imul_nn (2496389161/10000000000) (2502544423/10000000000) pt48.1 hd6.1 (by norm_num)) (imul_nx (-84881589/1250000000) (84881589/1250000000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9857322061/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9482466653/10000000000) := sin_encl2 _ (10169/2048) (iadd (-9857322061/10000000000) (-9482466653/10000000000) (imul_py (-4840900521/5000000000) (-1207248459/1250000000) pt48.2 hd6.1 (by norm_num)) (imul_px (-175521019/10000000000) (175521019/10000000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1817336449/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (636319427/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9857322061/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9482466653/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (265110033/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1038247389/10000000000) := imul_nn (265110033/5000000000) (1038247389/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3216729981/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2766573079/10000000000) := imul_px (-3216729981/10000000000) (-2766573079/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (625812407/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4756160279/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (455686067/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (211220719/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7r : (2523845463323529563/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (316696876758897201/8000000000000000) := imul_nn (2523845463323529563/64000000000000000) (316696876758897201/8000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1820295/1048576) (1979769/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3711/2048) (79737/1048576) (by norm_num) hx7
  have hc7r : (-390905703/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1643507741/10000000000) := cos_encl2 _ (3711/2048) (isub (-390905703/1250000000) (-1643507741/10000000000) (imul_py (-238883007/1000000000) (-476384659/2000000000) pt51.1 hd7.1 (by norm_num)) (imul_px (-369207777/5000000000) (369207777/5000000000) pt51.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9500753727/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9892137671/10000000000) := sin_encl2 _ (3711/2048) (iadd (9500753727/10000000000) (9892137671/10000000000) (imul_nn (9682407841/10000000000) (9710483557/10000000000) pt51.2 hd7.1 (by norm_num)) (imul_nx (-90827057/5000000000) (90827057/5000000000) pt51.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-390905703/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1643507741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9500753727/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9892137671/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-926778447/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-431287241/10000000000) := imul_px (-926778447/10000000000) (-431287241/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (155823493/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2931595753/10000000000) := imul_nn (155823493/625000000) (2931595753/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1576471181/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2162436519/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3525018279/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (9690658761/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp55 rp56 h1 h2
  have hx8r : (2697035679557534597/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1353716443634153277/32000000000000000) := imul_nn (2697035679557534597/64000000000000000) (1353716443634153277/32000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (1164461/262144) (1207123/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (579/128) (21331/262144) (by norm_num) hx8
  have hc8r : (-1338760893/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1072842671/10000000000) := cos_encl2 _ (579/128) (isub (-1338760893/5000000000) (-1072842671/10000000000) (imul_py (-1878291407/10000000000) (-37441461/200000000) pt54.1 hd8.1 (by norm_num)) (imul_nx (-799230379/10000000000) (799230379/10000000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2493714051/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1204582617/1250000000) := sin_encl2 _ (579/128) (iadd (-2493714051/2500000000) (-1204582617/1250000000) (imul_py (-1227752147/1250000000) (-2447374991/2500000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-38209757/2500000000) (38209757/2500000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1338760893/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1072842671/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2493714051/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1204582617/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-729964881/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-25683927/1000000000) := imul_px (-729964881/10000000000) (-25683927/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1359707839/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2307023227/10000000000) := imul_px (-1359707839/5000000000) (-2307023227/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (8465063/100000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (508504221/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (54132761/125000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3691817767/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp58 rp59 h1 h2
  have hx9r : (712450069200965837/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1430393199846459261/32000000000000000) := imul_nn (712450069200965837/16000000000000000) (1430393199846459261/32000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (572341/1048576) (752715/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (647/1024) (90187/1048576) (by norm_num) hx9
  have hc9r : (1882901331/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8577437887/10000000000) := cos_encl2 _ (647/1024) (isub (1882901331/2500000000) (8577437887/10000000000) (imul_nn (8039598069/10000000000) (4034722571/5000000000) pt57.1 hd9.1 (by norm_num)) (imul_px (-101598549/2000000000) (101598549/2000000000) pt57.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (5190381427/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6600317637/10000000000) := sin_encl2 _ (647/1024) (iadd (5190381427/10000000000) (6600317637/10000000000) (imul_nn (5884426541/10000000000) (5906272523/10000000000) pt57.2 hd9.1 (by norm_num)) (imul_px (-347022557/5000000000) (347022557/5000000000) pt57.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1882901331/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (8577437887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (5190381427/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6600317637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (831410601/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (434496519/2000000000) := imul_nn (831410601/5000000000) (434496519/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (143240981/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (417930021/2500000000) := imul_nn (143240981/1250000000) (417930021/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (1254663751/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6240516363/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (684568591/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (4527677809/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10r : (298645286561206367/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (749491447769852319/16000000000000000) := imul_nn (298645286561206367/6400000000000000) (749491447769852319/16000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2811257/1048576) (2999943/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (5675/2048) (94343/1048576) (by norm_num) hx10
  have hc10r : (-1929393867/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8957532309/10000000000) := cos_encl2 _ (5675/2048) (isub (-1929393867/2000000000) (-8957532309/10000000000) (imul_py (-1864222909/2000000000) (-9283387099/10000000000) pt60.1 hd10.1 (by norm_num)) (imul_px (-32585479/1000000000) (32585479/1000000000) pt60.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2768412639/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4460359509/10000000000) := sin_encl2 _ (5675/2048) (iadd (2768412639/10000000000) (4460359509/10000000000) (imul_nn (3607056581/10000000000) (3621715567/10000000000) pt60.2 hd10.1 (by norm_num)) (imul_nx (-419321971/5000000000) (419321971/5000000000) pt60.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-1929393867/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8957532309/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2768412639/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4460359509/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-2287658157/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-459862613/2500000000) := imul_px (-2287658157/10000000000) (-459862613/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (113700017/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (132214811/1250000000) := imul_nn (113700017/2000000000) (132214811/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (44333869/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4401065911/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6045048813/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (5056537053/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp64 rp65 h1 h2
  have hx11r : (1555035084409135949/32000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1561029822592320213/32000000000000000) := imul_nn (1555035084409135949/32000000000000000) (1561029822592320213/32000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (2418129/524288) (2516527/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4819/1024) (49199/524288) (by norm_num) hx11
  have hc11r : (-200344027/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (437657009/5000000000) := cos_encl2 _ (4819/1024) (isub (-200344027/2000000000) (437657009/5000000000) (imul_py (-31671253/5000000000) (-63063611/10000000000) pt63.1 hd11.1 (by norm_num)) (imul_nx (-938377629/10000000000) (938377629/10000000000) pt63.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-156339741/156250000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9949826833/10000000000) := sin_encl2 _ (4819/1024) (iadd (-156339741/156250000) (-9949826833/10000000000) (imul_py (-1999959877/2000000000) (-1244471359/1250000000) pt63.2 hd11.1 (by norm_num)) (imul_nx (-5944039/10000000000) (5944039/10000000000) pt63.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-200344027/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (437657009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-156339741/156250000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9949826833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-223808337/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (7822647/400000000) := imul_px (-223808337/10000000000) (7822647/400000000) hp11 hc11 (by norm_num)
  have hi11 : (-1117761697/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-239203609/1250000000) := imul_px (-1117761697/5000000000) (-239203609/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (-133687/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2298316043/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3809525419/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4099722617/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_nx (-1723737033/10000000000) (401061/5000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (77202413569/10000000000) (8340373199/500000000) hT hI11 (by norm_num)
  have e3 := icmul (-2461891707/10000000000) (86049117/400000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (73016784829/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (168959494027/10000000000) := iadd (73016784829/10000000000) (168959494027/10000000000) (iadd (9434834567/1250000000) (83404133051/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-43515119/10000000000) (46756367/5000000) hT hS11 (by norm_num)
  have f2 := imul_py (-3074791963/10000000000) (-1190476693/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (-12295378667/5000000000) (-2631239699/1250000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (11098439583/5000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (121178283297/10000000000) := isub (11098439583/5000000000) (121178283297/10000000000) (isub (573480787/5000000000) (96587525963/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-18334329/2500000000) (83928127/10000000000) hM hr11 (by norm_num)
  have u2 := imul_px (-45478929047/10000000000) (-38780885109/10000000000) hT hi11 (by norm_num)
  have hY := iadd (-45552266363/10000000000) (-19348478491/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-569137607/1250000000) (3978549373/10000000000) hT hr11 (by norm_num)
  have v2 := imul_nx (299004511/5000000000) (838321273/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-5391422129/10000000000) (3380540351/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-424065/1024) (-2054454345703/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1297/256) (1953/256) hT h2s (by norm_num)
  have g1 := imul_nx (-16197806641/2000000000) (92684846123/10000000000) hw hr11 (by norm_num)
  have g2 := imul_px (-17054598393/10000000000) (-9695221277/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-49021815799/5000000000) (41494812423/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1707412821/10000000000) (298391203/2000000000) hwi hr11 (by norm_num)
  have g4 := imul_nx (196573157607/2500000000) (925788308669/10000000000) hw hi11 (by norm_num)
  have hZI := isub (-92749572149/1000000000) (-784800674413/10000000000) g3 g4 (by norm_num)
  have hPR2 : (18324501707/2000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (192364336489/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13480126251/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (29482133677/2500000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18324501707/2000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (13480126251/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (5/8) (11/16) (651/32) (3748433/16777216) (18324501707/2000000000) (13480126251/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1297/64) ≤ t) (h4 : t ≤ (651/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1297/64) ≤ t ∧ t ≤ (651/32) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp66 rp67 h1 h2
  have hx2r : (449505946592520579/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (225619407272551467/16000000000000000) := imul_nn (449505946592520579/32000000000000000) (225619407272551467/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (776307/524288) (804749/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (193/128) (14221/524288) (by norm_num) hx2
  have hc2r : (179242081/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (900128147/10000000000) := cos_encl2 _ (193/128) (isub (179242081/5000000000) (900128147/10000000000) (imul_nn (314595191/5000000000) (629421927/10000000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-13535311/500000000) (13535311/500000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4979713837/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (249931111/250000000) := sin_encl2 _ (193/128) (iadd (4979713837/5000000000) (249931111/250000000) (imul_nn (997650037/1000000000) (311880367/312500000) pt36.2 hd2.1 (by norm_num)) (imul_px (-2134087/1250000000) (2134087/1250000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (179242081/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (900128147/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4979713837/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (249931111/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (53288977/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (558915727/10000000000) := imul_nn (53288977/2500000000) (558915727/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5921909749/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (6207579617/10000000000) := imul_nn (5921909749/10000000000) (6207579617/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2553288977/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (10558915727/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5921909749/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (6207579617/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp68 rp69 h1 h2
  have hx3r : (712450069200664933/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (715196599923518349/32000000000000000) := imul_nn (712450069200664933/32000000000000000) (715196599923518349/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3580369/1048576) (3670575/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (7081/2048) (45103/1048576) (by norm_num) hx3
  have hc3r : (-9638730229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9362652939/10000000000) := cos_encl2 _ (7081/2048) (isub (-9638730229/10000000000) (-9362652939/10000000000) (imul_py (-4752544043/5000000000) (-4748147541/5000000000) pt39.1 hd3.1 (by norm_num)) (imul_nx (-133642143/10000000000) (133642143/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1757911949/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2695254087/10000000000) := sin_encl2 _ (7081/2048) (iadd (-1757911949/5000000000) (-2695254087/10000000000) (imul_py (-31069761/100000000) (-620820377/2000000000) pt39.2 hd3.1 (by norm_num)) (imul_nx (-204423899/5000000000) (204423899/5000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9638730229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9362652939/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1757911949/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2695254087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4528966557/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2053656721/5000000000) := imul_px (-4528966557/10000000000) (-2053656721/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-206498269/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-591192123/5000000000) := imul_px (-206498269/1250000000) (-591192123/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (5684189351/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1290320457/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4269923597/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5025195371/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp70 rp71 h1 h2
  have hx4r : (899011893185644263/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (45123881454481389/1600000000000000) := imul_nn (899011893185644263/32000000000000000) (45123881454481389/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (3105229/1048576) (3218995/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (193/64) (56883/1048576) (by norm_num) hx4
  have hc4r : (-4994459891/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-983801387/1000000000) := cos_encl2 _ (193/64) (isub (-4994459891/5000000000) (-983801387/1000000000) (imul_py (-1240095701/1250000000) (-2476542011/2500000000) pt42.1 hd4.1 (by norm_num)) (imul_px (-34077087/5000000000) (34077087/5000000000) pt42.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (71631891/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (448632013/2500000000) := sin_encl2 _ (193/64) (iadd (71631891/1000000000) (448632013/2500000000) (imul_nn (156812397/1250000000) (628173893/5000000000) pt42.2 hd4.1 (by norm_num)) (imul_nx (-269090133/5000000000) (269090133/5000000000) pt42.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4994459891/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-983801387/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (71631891/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (448632013/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1925628411/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1739130817/5000000000) := imul_px (-1925628411/5000000000) (-1739130817/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (63314217/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (138377093/2000000000) := imul_nn (63314217/2500000000) (138377093/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1832932529/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2973340651/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (904636093/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1429270209/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp72 rp73 h1 h2
  have hx5r : (2087440972425817599/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (104774408099517849/3200000000000000) := imul_nn (2087440972425817599/64000000000000000) (104774408099517849/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1258589/1048576) (1390499/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2587/2048) (65955/1048576) (by norm_num) hx5
  have hc5r : (1211191531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3627313219/10000000000) := cos_encl2 _ (2587/2048) (isub (1211191531/5000000000) (3627313219/10000000000) (imul_nn (755463333/2500000000) (3027842949/10000000000) pt45.1 hd5.1 (by norm_num)) (imul_px (-59947027/1000000000) (59947027/1000000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9321287823/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9721041199/10000000000) := sin_encl2 _ (2587/2048) (iadd (9321287823/10000000000) (9721041199/10000000000) (imul_nn (4755868951/5000000000) (119132389/125000000) pt45.2 hd5.1 (by norm_num)) (imul_px (-190450079/10000000000) (190450079/10000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1211191531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3627313219/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9321287823/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9721041199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (724461093/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (599809609/5000000000) := imul_nn (724461093/10000000000) (599809609/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1393856833/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1607463587/5000000000) := imul_nn (1393856833/5000000000) (1607463587/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1278696811/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4172959869/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7310894131/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (893200801/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp74 rp75 h1 h2
  have hx6r : (2323912031587575937/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (233287082893608639/6400000000000000) := imul_nn (2323912031587575937/64000000000000000) (233287082893608639/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (641623/131072) (660009/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (10169/2048) (9193/131072) (by norm_num) hx6
  have hc6r : (1817336449/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (636319427/2000000000) := cos_encl2 _ (10169/2048) (isub (1817336449/10000000000) (636319427/2000000000) (imul_nn (2496389161/10000000000) (2502544423/10000000000) pt48.1 hd6.1 (by norm_num)) (imul_nx (-84881589/1250000000) (84881589/1250000000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9857322061/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9482466653/10000000000) := sin_encl2 _ (10169/2048) (iadd (-9857322061/10000000000) (-9482466653/10000000000) (imul_py (-4840900521/5000000000) (-1207248459/1250000000) pt48.2 hd6.1 (by norm_num)) (imul_px (-175521019/10000000000) (175521019/10000000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1817336449/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (636319427/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9857322061/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9482466653/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (118511813/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (232063299/2500000000) := imul_nn (118511813/2500000000) (232063299/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-2875942591/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2473475543/10000000000) := imul_px (-2875942591/10000000000) (-2473475543/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1515720437/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1020242613/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (221747577/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (6458532467/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp76 rp77 h1 h2
  have hx7r : (2523845463323529563/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (316696876758897201/8000000000000000) := imul_nn (2523845463323529563/64000000000000000) (316696876758897201/8000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1820295/1048576) (1979769/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3711/2048) (79737/1048576) (by norm_num) hx7
  have hc7r : (-390905703/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1643507741/10000000000) := cos_encl2 _ (3711/2048) (isub (-390905703/1250000000) (-1643507741/10000000000) (imul_py (-238883007/1000000000) (-476384659/2000000000) pt51.1 hd7.1 (by norm_num)) (imul_px (-369207777/5000000000) (369207777/5000000000) pt51.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9500753727/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9892137671/10000000000) := sin_encl2 _ (3711/2048) (iadd (9500753727/10000000000) (9892137671/10000000000) (imul_nn (9682407841/10000000000) (9710483557/10000000000) pt51.2 hd7.1 (by norm_num)) (imul_nx (-90827057/5000000000) (90827057/5000000000) pt51.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-390905703/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1643507741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9500753727/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9892137671/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-820648811/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1491791/39062500) := imul_px (-820648811/10000000000) (-1491791/39062500) hp7 hc7 (by norm_num)
  have hi7 : (2207670503/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2595885321/10000000000) := imul_nn (2207670503/10000000000) (2595885321/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2210792063/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4719314569/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6642622043/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2263604447/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp78 rp79 h1 h2
  have hx8r : (2697035679557534597/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1353716443634153277/32000000000000000) := imul_nn (2697035679557534597/64000000000000000) (1353716443634153277/32000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (1164461/262144) (1207123/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (579/128) (21331/262144) (by norm_num) hx8
  have hc8r : (-1338760893/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1072842671/10000000000) := cos_encl2 _ (579/128) (isub (-1338760893/5000000000) (-1072842671/10000000000) (imul_py (-1878291407/10000000000) (-37441461/200000000) pt54.1 hd8.1 (by norm_num)) (imul_nx (-799230379/10000000000) (799230379/10000000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2493714051/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1204582617/1250000000) := sin_encl2 _ (579/128) (iadd (-2493714051/2500000000) (-1204582617/1250000000) (imul_py (-1227752147/1250000000) (-2447374991/2500000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-38209757/2500000000) (38209757/2500000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1338760893/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1072842671/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2493714051/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1204582617/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-160250337/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-7048039/312500000) := imul_px (-160250337/2500000000) (-7048039/312500000) hp8 hc8 (by norm_num)
  have hi8 : (-119399519/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1012928573/5000000000) := imul_px (-119399519/500000000) (-1012928573/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (313958143/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4493777321/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4254631663/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3514280321/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp80 rp81 h1 h2
  have hx9r : (712450069200965837/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1430393199846459261/32000000000000000) := imul_nn (712450069200965837/16000000000000000) (1430393199846459261/32000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (572341/1048576) (752715/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (647/1024) (90187/1048576) (by norm_num) hx9
  have hc9r : (1882901331/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8577437887/10000000000) := cos_encl2 _ (647/1024) (isub (1882901331/2500000000) (8577437887/10000000000) (imul_nn (8039598069/10000000000) (4034722571/5000000000) pt57.1 hd9.1 (by norm_num)) (imul_px (-101598549/2000000000) (101598549/2000000000) pt57.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (5190381427/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6600317637/10000000000) := sin_encl2 _ (647/1024) (iadd (5190381427/10000000000) (6600317637/10000000000) (imul_nn (5884426541/10000000000) (5906272523/10000000000) pt57.2 hd9.1 (by norm_num)) (imul_px (-347022557/5000000000) (347022557/5000000000) pt57.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1882901331/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (8577437887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (5190381427/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6600317637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1449456897/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1893721753/10000000000) := imul_nn (1449456897/10000000000) (1893721753/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (62430533/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1457214293/10000000000) := imul_nn (62430533/625000000) (1457214293/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (754811903/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3193749537/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5253520191/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1697154987/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp82 rp83 h1 h2
  have hx10r : (298645286561206367/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (749491447769852319/16000000000000000) := imul_nn (298645286561206367/6400000000000000) (749491447769852319/16000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2811257/1048576) (2999943/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (5675/2048) (94343/1048576) (by norm_num) hx10
  have hc10r : (-1929393867/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8957532309/10000000000) := cos_encl2 _ (5675/2048) (isub (-1929393867/2000000000) (-8957532309/10000000000) (imul_py (-1864222909/2000000000) (-9283387099/10000000000) pt60.1 hd10.1 (by norm_num)) (imul_px (-32585479/1000000000) (32585479/1000000000) pt60.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2768412639/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4460359509/10000000000) := sin_encl2 _ (5675/2048) (iadd (2768412639/10000000000) (4460359509/10000000000) (imul_nn (3607056581/10000000000) (3621715567/10000000000) pt60.2 hd10.1 (by norm_num)) (imul_nx (-419321971/5000000000) (419321971/5000000000) pt60.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-1929393867/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8957532309/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2768412639/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4460359509/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1981030853/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-398224511/2500000000) := imul_px (-1981030853/10000000000) (-398224511/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (492300661/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (228986677/2500000000) := imul_nn (492300661/10000000000) (228986677/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1038216759/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (479460103/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1436455213/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (9401721643/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-749156411/5000000000) (-259554189/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (116442650703/10000000000) (7650650987/400000000) hT hI10 (by norm_num)
  have e3 := icmul (-1981030853/1000000000) (-398224511/250000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (95134029351/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (87538870023/5000000000) := iadd (95134029351/10000000000) (87538870023/5000000000) (iadd (114944337881/10000000000) (95503360243/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10520055753/5000000000) (19508032941/2000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-1469019007/5000000000) (-1436455213/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (492300661/1000000000) (228986677/250000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (13317099639/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (95555196109/10000000000) := isub (13317099639/10000000000) (95555196109/10000000000) (isub (22476566719/10000000000) (100478202719/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (398224511/10000000000) (309536071/5000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (9976780583/10000000000) (18633790841/10000000000) hT hi10 (by norm_num)
  have hY := iadd (5187502547/5000000000) (19252862983/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-157428111/39062500) (-16140537211/5000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-286233347/10000000000) (-24615033/2000000000) hM hi10 (by norm_num)
  have hYI := isub (-40178521251/10000000000) (-1279793643/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-424041/1024) (-2054337158203/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3891/512) (651/64) hT h2s (by norm_num)
  have g1 := imul_nx (654469928203/10000000000) (820349906189/10000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (1870646359/5000000000) (9316895421/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (658211220921/10000000000) (82966680161/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-157428111/78125000) (-3026350727/2500000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-379295857429/10000000000) (-10113515409/500000000) hw hi10 (by norm_num)
  have hZI := isub (45529877493/2500000000) (367190454521/10000000000) g3 g4 (by norm_num)
  have hPR2 : (45496345683/5000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (176804127513/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (30832182759/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (11870437719/1000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (45496345683/5000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (30832182759/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (11/16) (3/4) (651/32) (1722623/8388608) (45496345683/5000000000) (30832182759/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (651/32) ≤ t) (h4 : t ≤ (2609/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (651/32) ≤ t ∧ t ≤ (2609/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp85 rp86 h1 h2
  have hx2r : (225619407271959057/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (904210497041607953/64000000000000000) := imul_nn (225619407271959057/16000000000000000) (904210497041607953/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1609311/1048576) (1637793/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3171/2048) (14241/1048576) (by norm_num) hx2
  have hc2r : (8874673/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (180162237/5000000000) := cos_encl2 _ (3171/2048) (isub (8874673/1000000000) (180162237/5000000000) (imul_nn (224525247/10000000000) (224545957/10000000000) pt84.1 hd2.1 (by norm_num)) (imul_px (-135778517/10000000000) (135778517/10000000000) pt84.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9993506993/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000528259/10000000000) := sin_encl2 _ (3171/2048) (iadd (9993506993/10000000000) (10000528259/10000000000) (imul_nn (4998278307/5000000000) (4998739319/5000000000) pt84.2 hd2.1 (by norm_num)) (imul_px (-3049621/10000000000) (3049621/10000000000) pt84.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (8874673/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (180162237/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9993506993/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (10000528259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (3004643/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (12739397/500000000) := imul_nn (3004643/500000000) (12739397/500000000) hp2 hc2 (by norm_num)
  have hi2 : (3383439701/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1414288603/2000000000) := imul_nn (3383439701/5000000000) (1414288603/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (503004643/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (512739397/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3383439701/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1414288603/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp88 rp89 h1 h2
  have hx3r : (357598299961166439/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2866279461137418391/128000000000000000) := imul_nn (357598299961166439/16000000000000000) (2866279461137418391/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (114699/32768) (116117/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (7213/2048) (709/32768) (by norm_num) hx3
  have hc3r : (-9365568453/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4601365211/5000000000) := cos_encl2 _ (7213/2048) (isub (-9365568453/10000000000) (-4601365211/5000000000) (imul_py (-4642618089/5000000000) (-9283062697/10000000000) pt87.1 hd3.1 (by norm_num)) (imul_nx (-3213291/400000000) (3213291/400000000) pt87.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-489204711/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3510959991/10000000000) := sin_encl2 _ (7213/2048) (iadd (-489204711/1250000000) (-3510959991/10000000000) (imul_py (-3712733377/10000000000) (-1855932151/5000000000) pt87.2 hd3.1 (by norm_num)) (imul_nx (-200904311/10000000000) (200904311/10000000000) pt87.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9365568453/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4601365211/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-489204711/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3510959991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2703607523/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-496061923/1000000000) := imul_px (-2703607523/5000000000) (-496061923/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (-141221277/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1892540023/10000000000) := imul_px (-141221277/625000000) (-1892540023/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2326438907/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (529416871/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (450733897/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (323681437/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp91 rp92 h1 h2
  have hx4r : (451238814544220829/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (180842099408205751/6400000000000000) := imul_nn (451238814544220829/16000000000000000) (180842099408205751/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1609311/524288) (1637793/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (3171/1024) (14241/524288) (by norm_num) hx4
  have hc4r : (-1000211123/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9974035113/10000000000) := cos_encl2 _ (3171/1024) (isub (-1000211123/1000000000) (-9974035113/10000000000) (imul_py (-9989915823/10000000000) (-249655763/250000000) pt90.1 hd4.1 (by norm_num)) (imul_px (-12195407/10000000000) (12195407/10000000000) pt90.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (177461443/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (45020643/625000000) := sin_encl2 _ (3171/1024) (iadd (177461443/10000000000) (45020643/625000000) (imul_nn (8976261/200000000) (448978681/10000000000) pt90.2 hd4.1 (by norm_num)) (imul_nx (-271351607/10000000000) (271351607/10000000000) pt90.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-1000211123/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9974035113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (177461443/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (45020643/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-625132101/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1143278451/2500000000) := imul_px (-625132101/1250000000) (-1143278451/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (20341601/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (36016523/1000000000) := imul_nn (20341601/2500000000) (36016523/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (-174089497/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (360527453/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2294352687/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2769534111/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp94 rp95 h1 h2
  have hx5r : (1047744080993991717/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (419902351354288891/12800000000000000) := imul_nn (1047744080993991717/32000000000000000) (419902351354288891/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1390299/1048576) (1456421/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (695/512) (33061/1048576) (by norm_num) hx5
  have hc5r : (1808393701/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (606433561/2500000000) := cos_encl2 _ (695/512) (isub (1808393701/10000000000) (606433561/2500000000) (imul_nn (423307539/2000000000) (8470361/40000000) pt93.1 hd5.1 (by norm_num)) (imul_px (-154071997/5000000000) (154071997/5000000000) pt93.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1212699361/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1967997101/2000000000) := sin_encl2 _ (695/512) (iadd (1212699361/1250000000) (1967997101/2000000000) (imul_nn (1953672259/2000000000) (4886609549/5000000000) pt93.2 hd5.1 (by norm_num)) (imul_px (-66766407/10000000000) (66766407/10000000000) pt93.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1808393701/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (606433561/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1212699361/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1967997101/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (91418099/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (542410877/5000000000) := imul_nn (91418099/1250000000) (542410877/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (784697591/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (880115401/2000000000) := imul_nn (784697591/2000000000) (880115401/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (191582899/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (90293833/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8512193329/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9939645227/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp97 rp98 h1 h2
  have hx6r : (1166435414466855771/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (934940091043663501/25600000000000000) := imul_nn (1166435414466855771/32000000000000000) (934940091043663501/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (5279765/1048576) (5353451/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (649/128) (36843/1048576) (by norm_num) hx6
  have hc6r : (3172043427/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1916198071/5000000000) := cos_encl2 _ (649/128) (isub (3172043427/10000000000) (1916198071/5000000000) (imul_nn (350113853/1000000000) (3503301039/10000000000) pt96.1 hd6.1 (by norm_num)) (imul_nx (-329095103/10000000000) (329095103/10000000000) pt96.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9489355727/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4618694307/5000000000) := sin_encl2 _ (649/128) (iadd (-9489355727/10000000000) (-4618694307/5000000000) (imul_py (-9366262961/10000000000) (-468024069/500000000) pt96.2 hd6.1 (by norm_num)) (imul_px (-61546383/5000000000) (61546383/5000000000) pt96.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3172043427/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1916198071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9489355727/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4618694307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (578893781/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (195571211/1250000000) := imul_nn (578893781/5000000000) (195571211/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-1937007263/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1685811353/5000000000) := imul_px (-1937007263/5000000000) (-1685811353/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (19261917/125000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (842611587/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4638178803/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (6568022521/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp100 rp101 h1 h2
  have hx7r : (1266787507034400729/32000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1269219894721909059/32000000000000000) := imul_nn (1266787507034400729/32000000000000000) (1269219894721909059/32000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (989617/524288) (1029711/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (493/256) (20047/524288) (by norm_num) hx7
  have hc7r : (-958572149/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3114695123/10000000000) := cos_encl2 _ (493/256) (isub (-958572149/2500000000) (-3114695123/10000000000) (imul_py (-695152457/2000000000) (-1736610717/5000000000) pt99.1 hd7.1 (by norm_num)) (imul_px (-358526311/10000000000) (358526311/10000000000) pt99.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (230919037/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (148584667/156250000) := sin_encl2 _ (493/256) (iadd (230919037/250000000) (148584667/156250000) (imul_nn (74957303/80000000) (9376517293/10000000000) pt99.2 hd7.1 (by norm_num)) (imul_nx (-26580279/2000000000) (26580279/2000000000) pt99.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-958572149/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3114695123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (230919037/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (148584667/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1449225417/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1042431983/10000000000) := imul_px (-1449225417/10000000000) (-1042431983/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3091376591/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1797111891/5000000000) := imul_nn (3091376591/10000000000) (1797111891/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (91727943/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (465602873/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3864777697/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (10162246303/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp103 rp104 h1 h2
  have hx8r : (1353716443632964551/32000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5425262982245016743/128000000000000000) := imul_nn (1353716443632964551/32000000000000000) (5425262982245016743/128000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (4827933/1048576) (4913379/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (9513/2048) (42723/1048576) (by norm_num) hx8
  have hc8r : (-539849509/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-266112213/10000000000) := cos_encl2 _ (9513/2048) (isub (-539849509/5000000000) (-266112213/10000000000) (imul_py (-336592499/5000000000) (-672626233/10000000000) pt102.1 hd8.1 (by norm_num)) (imul_nx (-20325701/500000000) (20325701/500000000) pt102.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-10004743503/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1988321153/2000000000) := sin_encl2 _ (9513/2048) (iadd (-10004743503/10000000000) (-1988321153/2000000000) (imul_py (-9977315369/10000000000) (-9969033899/10000000000) pt102.2 hd8.1 (by norm_num)) (imul_nx (-13714067/5000000000) (13714067/5000000000) pt102.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-539849509/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-266112213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-10004743503/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1988321153/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-381731403/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-82618347/10000000000) := imul_px (-381731403/10000000000) (-82618347/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1768606209/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-3086513899/10000000000) := imul_px (-1768606209/5000000000) (-3086513899/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-14500173/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1122698009/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (65505359/156250000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1768933101/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp106 rp107 h1 h2
  have hx9r : (357598299961317471/8000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (5732558922272522599/128000000000000000) := imul_nn (357598299961317471/8000000000000000) (5732558922272522599/128000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (47001/65536) (52647/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (1557/2048) (2823/65536) (by norm_num) hx9
  have hc9r : (6943051553/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1885861677/2500000000) := cos_encl2 _ (1557/2048) (isub (6943051553/10000000000) (1885861677/2500000000) (imul_nn (7239887601/10000000000) (362330533/500000000) pt105.1 hd9.1 (by norm_num)) (imul_px (-18552253/625000000) (18552253/625000000) pt105.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (3286254809/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7203206457/10000000000) := sin_encl2 _ (1557/2048) (iadd (3286254809/5000000000) (7203206457/10000000000) (imul_nn (3442330721/5000000000) (6891054633/10000000000) pt105.2 hd9.1 (by norm_num)) (imul_px (-19509489/625000000) (19509489/625000000) pt105.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6943051553/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1885861677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (3286254809/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7203206457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (403476939/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (502896687/2000000000) := imul_nn (403476939/2000000000) (502896687/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (190971941/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (600267491/2500000000) := imul_nn (190971941/1000000000) (600267491/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (345476247/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4759879453/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3051031193/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (148075037/156250000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp109 rp110 h1 h2
  have hx10r : (149898289553851461/3200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3003722253811896621/64000000000000000) := imul_nn (149898289553851461/3200000000000000) (3003722253811896621/64000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (1499805/524288) (1547107/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (5951/2048) (23651/524288) (by norm_num) hx10
  have hc10r : (-2457151723/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-960791043/1000000000) := cos_encl2 _ (5951/2048) (isub (-2457151723/2500000000) (-960791043/1000000000) (imul_py (-9723205283/10000000000) (-9713312039/10000000000) pt108.1 hd10.1 (by norm_num)) (imul_px (-105401609/10000000000) (105401609/10000000000) pt108.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1895512017/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2775130633/10000000000) := sin_encl2 _ (5951/2048) (iadd (1895512017/10000000000) (2775130633/10000000000) (imul_nn (2334132639/10000000000) (2336510011/10000000000) pt108.2 hd10.1 (by norm_num)) (imul_nx (-219310311/5000000000) (219310311/5000000000) pt108.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-2457151723/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-960791043/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1895512017/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2775130633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-621615969/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-263104747/1000000000) := imul_px (-621615969/2000000000) (-263104747/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (519070419/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (877573769/10000000000) := imul_nn (519070419/10000000000) (877573769/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-138069861/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2128831983/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1324226561/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (10354376137/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp112 rp113 h1 h2
  have hx11r : (780514911295564767/16000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6256108766733277167/128000000000000000) := imul_nn (780514911295564767/16000000000000000) (6256108766733277167/128000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (629119/131072) (641409/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (4963/1024) (6145/131072) (by norm_num) hx11
  have hc11r : (87279773/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (901739809/5000000000) := cos_encl2 _ (4963/1024) (isub (87279773/1000000000) (901739809/5000000000) (imul_nn (167175371/1250000000) (66943719/500000000) pt111.1 hd11.1 (by norm_num)) (imul_nx (-232302619/5000000000) (232302619/5000000000) pt111.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-9972735411/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2459076137/2500000000) := sin_encl2 _ (4963/1024) (iadd (-9972735411/10000000000) (-2459076137/2500000000) (imul_py (-9909965459/10000000000) (-19798149/20000000) pt111.2 hd11.1 (by norm_num)) (imul_px (-1961561/312500000) (1961561/312500000) pt111.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (87279773/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (901739809/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-9972735411/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2459076137/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (56633059/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (108753957/2000000000) := imul_nn (56633059/2500000000) (108753957/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (-3006894079/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-1276492817/5000000000) := imul_px (-3006894079/10000000000) (-1276492817/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-577083187/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (334075221/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1807119363/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7801390503/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp115 rp116 h1 h2
  have hx12r : (1617674229011378013/32000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (6483121449299221837/128000000000000000) := imul_nn (1617674229011378013/32000000000000000) (6483121449299221837/128000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (75191/262144) (100681/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (687/2048) (12745/262144) (by norm_num) hx12
  have hc12r : (9271417009/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9602673533/10000000000) := cos_encl2 _ (687/2048) (isub (9271417009/10000000000) (9602673533/10000000000) (imul_nn (9431465291/10000000000) (9442625251/10000000000) pt114.1 hd12.1 (by norm_num)) (imul_px (-80024141/5000000000) (80024141/5000000000) pt114.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (56579173/200000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3751018381/10000000000) := sin_encl2 _ (687/2048) (iadd (56579173/200000000) (3751018381/10000000000) (imul_nn (657608639/2000000000) (822983459/2500000000) pt114.2 hd12.1 (by norm_num)) (imul_px (-91816909/2000000000) (91816909/2000000000) pt114.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (9271417009/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (9602673533/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (56579173/200000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3751018381/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (572857273/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (1386027371/5000000000) := imul_nn (572857273/2500000000) (1386027371/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (139835327/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (270706597/2500000000) := imul_nn (139835327/2000000000) (270706597/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (568631359/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (544465651/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4313415361/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8884216891/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp118 rp119 h1 h2
  have hx13r : (1669782031706849949/32000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (669195287361947987/12800000000000000) := imul_nn (1669782031706849949/32000000000000000) (669195287361947987/12800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2008233/1048576) (2113367/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4025/2048) (52567/1048576) (by norm_num) hx13
  have hc13r : (-1076650083/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688080821/5000000000) := cos_encl2 _ (4025/2048) (isub (-1076650083/2500000000) (-1688080821/5000000000) (imul_py (-1921898021/5000000000) (-959741483/2500000000) pt117.1 hd13.1 (by norm_num)) (imul_px (-46280429/1000000000) (46280429/1000000000) pt117.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (9027454283/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4712223851/5000000000) := sin_encl2 _ (4025/2048) (iadd (9027454283/10000000000) (4712223851/5000000000) (imul_nn (9220150689/10000000000) (72123057/78125000) pt117.2 hd13.1 (by norm_num)) (imul_nx (-96348203/5000000000) (96348203/5000000000) pt117.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1076650083/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1688080821/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (9027454283/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (4712223851/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-597218333/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-199420531/2500000000) := imul_px (-597218333/5000000000) (-199420531/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (266613379/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1306936449/5000000000) := imul_nn (266613379/1250000000) (1306936449/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-14293487/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (2323487193/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6446322393/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (11498089789/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp121 rp122 h1 h2
  have hx14r : (21475329019736529/400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (860662571621067571/16000000000000000) := imul_nn (21475329019736529/400000000000000) (860662571621067571/16000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 8 (1794551/524288) (1848841/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (1779/512) (27145/524288) (by norm_num) hx14
  have hc14r : (-9619855001/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9268687977/10000000000) := cos_encl2 _ (1779/512) (isub (-9619855001/10000000000) (-9268687977/10000000000) (imul_py (-9450604927/10000000000) (-9437938051/10000000000) pt120.1 hd14.1 (by norm_num)) (imul_nx (-84625037/5000000000) (84625037/5000000000) pt120.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3758259827/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-693817157/2500000000) := sin_encl2 _ (1779/512) (iadd (-3758259827/10000000000) (-693817157/2500000000) (imul_py (-1634477479/5000000000) (-3264573497/10000000000) pt120.2 hd14.1 (by norm_num)) (imul_nx (-489304869/10000000000) (489304869/10000000000) pt120.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-9619855001/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9268687977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3758259827/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-693817157/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-128550789/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1050245893/5000000000) := imul_px (-128550789/500000000) (-1050245893/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1004437731/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-628937879/10000000000) := imul_px (-1004437731/10000000000) (-628937879/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-82130929/312500000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (12732413/50000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (2720942331/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1086915191/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp124 rp125 h1 h2
  have hx15r : (1762940680916927421/32000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (27598839744835931/500000000000000) := imul_nn (1762940680916927421/32000000000000000) (27598839744835931/500000000000000) hT hL15 (by norm_num)
  have hx15 := ared 8 (5060855/1048576) (5171977/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (9993/2048) (55561/1048576) (by norm_num) hx15
  have hc15r : (1137470677/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (436960397/2000000000) := cos_encl2 _ (9993/2048) (isub (1137470677/10000000000) (436960397/2000000000) (imul_nn (829984773/5000000000) (415575779/2500000000) pt123.1 hd15.1 (by norm_num)) (imul_nx (-522498869/10000000000) (522498869/10000000000) pt123.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-4974475087/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9758946083/10000000000) := sin_encl2 _ (9993/2048) (iadd (-4974475087/5000000000) (-9758946083/10000000000) (imul_py (-4930434777/5000000000) (-9847026703/10000000000) pt123.2 hd15.1 (by norm_num)) (imul_px (-4404031/500000000) (4404031/500000000) pt123.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1137470677/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (436960397/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-4974475087/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9758946083/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (247963991/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (564113767/10000000000) := imul_nn (247963991/10000000000) (564113767/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1284404673/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-26592633/125000000) := imul_px (-1284404673/5000000000) (-26592633/125000000) hp15 hs15 (by norm_num)
  have hS15 : (-2380225737/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (3110596367/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (718268829/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (874174127/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp127 rp128 h1 h2
  have hx16r : (902477629088743071/16000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1808420994081480921/32000000000000000) := imul_nn (902477629088743071/16000000000000000) (1808420994081480921/32000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 8 (1609311/262144) (1637793/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (3171/512) (14241/262144) (by norm_num) hx16
  have hc16r : (9896254599/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (156381501/156250000) := cos_encl2 _ (3171/512) (isub (9896254599/10000000000) (156381501/156250000) (imul_nn (4972493517/5000000000) (9959683629/10000000000) pt126.1 hd16.1 (by norm_num)) (imul_nx (-9746487/2000000000) (9746487/2000000000) pt126.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-1438112693/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3546673/100000000) := sin_encl2 _ (3171/512) (iadd (-1438112693/10000000000) (-3546673/100000000) (imul_py (-448525923/5000000000) (-895728147/10000000000) pt126.2 hd16.1 (by norm_num)) (imul_px (-541060847/10000000000) (541060847/10000000000) pt126.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (9896254599/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (156381501/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-1438112693/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-3546673/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (2080429957/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (250210521/1000000000) := imul_nn (2080429957/10000000000) (250210521/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (-71905669/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-4659973/625000000) := imul_px (-71905669/2000000000) (-4659973/625000000) hp16 hs16 (by norm_num)
  have hS16 : (-14989789/500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (5612701577/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (2513546971/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (4333590851/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (-2806350789/10000000000) (14989789/1000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (51134971191/10000000000) (11041346221/625000000) hT hI16 (by norm_num)
  have e3 := icmul (2080429957/625000000) (250210521/62500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (40807749857/5000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (108422560393/5000000000) := iadd (40807749857/5000000000) (108422560393/5000000000) (iadd (24164310201/5000000000) (88405718713/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-6110681173/10000000000) (114402643863/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-4333590851/10000000000) (-1099676799/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (-71905669/125000000) (-4659973/39062500) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (-1909025643/5000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (62244344117/5000000000) := isub (-1909025643/5000000000) (62244344117/5000000000) (isub (-2505502187/5000000000) (59368117357/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-250210521/2000000000) (-455094053/5000000000) hM hr16 (by norm_num)
  have u2 := imul_px (-1465639769/2000000000) (-1516821211/10000000000) hT hi16 (by norm_num)
  have hY := iadd (-171585029/200000000) (-2427009317/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (42323746937/10000000000) (50999941351/10000000000) hT hr16 (by norm_num)
  have v2 := imul_nx (32619811/10000000000) (179764173/10000000000) hM hi16 (by norm_num)
  have hYI := isub (10535995691/2500000000) (2548366077/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2078701477051/5000000000) (-424025/1024) hm hsq (by norm_num)
  have hwi := imul_nn (0) (2609/1024) hT h2s (by norm_num)
  have g1 := imul_py (-1040225959153/10000000000) (-861478820817/10000000000) hw hr16 (by norm_num)
  have g2 := imul_px (-114503107/1250000000) (0) hwi hi16 (by norm_num)
  have hZ := iadd (-1041141984009/10000000000) (-861478820817/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (6374992669/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_nx (15437070713/5000000000) (149470420359/10000000000) hw hi16 (by norm_num)
  have hZI := isub (-149470420359/10000000000) (-24499148757/10000000000) g3 g4 (by norm_num)
  have hPR2 : (77406389871/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (216647877653/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-30080203829/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (103289097119/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (77406389871/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 16 σ t (1/2) (9/16) (2609/128) (2097153/8388608) (77406389871/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (2609/128) ≤ t) (h4 : t ≤ (1307/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2609/128) ≤ t ∧ t ≤ (1307/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp130 rp131 h1 h2
  have hx2r : (904210497039233763/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (452971682496505019/32000000000000000) := imul_nn (904210497039233763/64000000000000000) (452971682496505019/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (409447/262144) (416665/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3227/2048) (3609/262144) (by norm_num) hx2
  have hc2r : (-23317907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (88802939/10000000000) := cos_encl2 _ (3227/2048) (isub (-23317907/1250000000) (88802939/10000000000) (imul_py (-1954899/400000000) (-24433921/5000000000) pt129.1 hd2.1 (by norm_num)) (imul_px (-137670781/10000000000) (137670781/10000000000) pt129.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9998260059/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000276707/5000000000) := sin_encl2 _ (3227/2048) (iadd (9998260059/10000000000) (5000276707/5000000000) (imul_nn (9998932899/10000000000) (4999940287/5000000000) pt129.2 hd2.1 (by norm_num)) (imul_nx (-16821/250000000) (16821/250000000) pt129.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-23317907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (88802939/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9998260059/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5000276707/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-131906033/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (7849147/1250000000) := imul_px (-131906033/10000000000) (7849147/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (3459171977/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3535730401/5000000000) := imul_nn (3459171977/5000000000) (3535730401/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (9868093967/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1257849147/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3459171977/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3535730401/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp133 rp134 h1 h2
  have hx3r : (1433139730566333701/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1435886261290381693/64000000000000000) := imul_nn (1433139730566333701/64000000000000000) (1435886261290381693/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3715367/1048576) (3760857/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (7301/2048) (22745/1048576) (by norm_num) hx3
  have hc3r : (-4603147369/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2256481767/2500000000) := cos_encl2 _ (7301/2048) (isub (-4603147369/5000000000) (-2256481767/2500000000) (imul_py (-9117183343/10000000000) (-9115038463/10000000000) pt132.1 hd3.1 (by norm_num)) (imul_nx (-17822279/2000000000) (17822279/2000000000) pt132.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-134560077/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-781885693/2000000000) := sin_encl2 _ (7301/2048) (iadd (-134560077/312500000) (-781885693/2000000000) (imul_py (-4108158701/10000000000) (-1026798057/2500000000) pt132.2 hd3.1 (by norm_num)) (imul_nx (-197763763/10000000000) (197763763/10000000000) pt132.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4603147369/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2256481767/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-134560077/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-781885693/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5315258297/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1258812523/2500000000) := imul_px (-5315258297/10000000000) (-1258812523/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-124301311/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-545233467/2500000000) := imul_px (-124301311/500000000) (-545233467/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (455283567/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1256885771/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2216158867/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2445263467/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp136 rp137 h1 h2
  have hx4r : (1808420994079680711/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (90594336499242973/3200000000000000) := imul_nn (1808420994079680711/64000000000000000) (90594336499242973/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (3275503/1048576) (3332369/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (6453/2048) (28433/1048576) (by norm_num) hx4
  have hc4r : (-10002086839/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9993374641/10000000000) := cos_encl2 _ (6453/2048) (isub (-10002086839/10000000000) (-9993374641/10000000000) (imul_py (-9999568831/10000000000) (-9995892649/10000000000) pt135.1 hd4.1 (by norm_num)) (imul_nx (-314751/1250000000) (314751/1250000000) pt135.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-364007719/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7132779/400000000) := sin_encl2 _ (6453/2048) (iadd (-364007719/10000000000) (7132779/400000000) (imul_py (-11607649/1250000000) (-23206763/2500000000) pt135.2 hd4.1 (by norm_num)) (imul_nx (-271146527/10000000000) (271146527/10000000000) pt135.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-10002086839/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9993374641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-364007719/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (7132779/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1250261153/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-4784842657/10000000000) := imul_px (-1250261153/2500000000) (-4784842657/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-182003903/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (89159759/10000000000) := imul_px (-182003903/10000000000) (89159759/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (-224104471/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (242700427/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (4250313831/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4979686693/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp139 rp140 h1 h2
  have hx5r : (4199023513538132703/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (210353535155253193/6400000000000000) := imul_nn (4199023513538132703/128000000000000000) (210353535155253193/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (728205/524288) (761203/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (2909/2048) (16499/524288) (by norm_num) hx5
  have hc5r : (593158053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (452335289/2500000000) := cos_encl2 _ (2909/2048) (isub (593158053/5000000000) (452335289/2500000000) (imul_nn (748728853/5000000000) (374549889/2500000000) pt138.1 hd5.1 (by norm_num)) (imul_px (-388927/12500000) (388927/12500000) pt138.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1967017977/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2483570079/2500000000) := sin_encl2 _ (2909/2048) (iadd (1967017977/2000000000) (2483570079/2500000000) (imul_nn (2470559311/2500000000) (9887132957/10000000000) pt138.2 hd5.1 (by norm_num)) (imul_px (-47147359/10000000000) (47147359/10000000000) pt138.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (593158053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (452335289/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1967017977/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2483570079/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (504513089/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (404581139/5000000000) := imul_nn (504513089/10000000000) (404581139/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4182638641/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4442746943/10000000000) := imul_nn (4182638641/10000000000) (4442746943/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (56304147/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (210372541/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1054119059/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2355608409/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp142 rp143 h1 h2
  have hx6r : (4674700455213558689/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (468365925256446223/12800000000000000) := imul_nn (4674700455213558689/128000000000000000) (468365925256446223/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (5353091/1048576) (5426557/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (10527/2048) (36733/1048576) (by norm_num) hx6
  have hc6r : (956732263/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4466975973/10000000000) := cos_encl2 _ (10527/2048) (isub (956732263/2500000000) (4466975973/10000000000) (imul_nn (4145679843/10000000000) (2074112591/5000000000) pt141.1 hd6.1 (by norm_num)) (imul_nx (-318750791/10000000000) (318750791/10000000000) pt141.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1848868251/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-357924901/400000000) := sin_encl2 _ (10527/2048) (iadd (-1848868251/2000000000) (-357924901/400000000) (imul_py (-284344483/312500000) (-2273360081/2500000000) pt141.2 hd6.1 (by norm_num)) (imul_px (-145317799/10000000000) (145317799/10000000000) pt141.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (956732263/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4466975973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1848868251/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-357924901/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (147726159/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (28494311/156250000) := imul_nn (147726159/1000000000) (28494311/156250000) hp6 hc6 (by norm_num)
  have hi6 : (-1886993877/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1727065949/5000000000) := imul_px (-1886993877/5000000000) (-1727065949/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1533565737/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2875498609/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2329482359/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2984150869/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp145 rp146 h1 h2
  have hx7r : (5076879578882874811/128000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (635826141204114657/16000000000000000) := imul_nn (5076879578882874811/128000000000000000) (635826141204114657/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2059273/1048576) (2139127/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1025/512) (39927/1048576) (by norm_num) hx7
  have hc7r : (-452514639/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191513209/500000000) := cos_encl2 _ (1025/512) (isub (-452514639/1000000000) (-191513209/500000000) (imul_py (-4179220133/10000000000) (-4176190437/10000000000) pt144.1 hd7.1 (by norm_num)) (imul_px (-345926257/10000000000) (345926257/10000000000) pt144.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2229777359/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (924396271/1000000000) := sin_encl2 _ (1025/512) (iadd (2229777359/2500000000) (924396271/1000000000) (imul_nn (9078243083/10000000000) (9084829063/10000000000) pt144.2 hd7.1 (by norm_num)) (imul_nx (-159133647/10000000000) (159133647/10000000000) pt144.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-452514639/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-191513209/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2229777359/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (924396271/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1710345217/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-136229193/1000000000) := imul_px (-1710345217/10000000000) (-136229193/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (1586108717/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (698778163/2000000000) := imul_nn (1586108717/5000000000) (698778163/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (-4419487/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1513206679/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (978897769/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (9462192553/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp148 rp149 h1 h2
  have hx8r : (5425262982240252709/128000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2717830094976710189/64000000000000000) := imul_nn (5425262982240252709/128000000000000000) (2717830094976710189/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (2456683/524288) (2499477/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (605/128) (21397/524288) (by norm_num) hx8
  have hc8r : (-266461977/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (274902423/5000000000) := cos_encl2 _ (605/128) (isub (-266461977/10000000000) (274902423/5000000000) (imul_nn (70806209/5000000000) (141730451/10000000000) pt147.1 hd8.1 (by norm_num)) (imul_nx (-81614879/2000000000) (81614879/2000000000) pt147.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2501194953/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9984884263/10000000000) := sin_encl2 _ (605/128) (iadd (-2501194953/2500000000) (-9984884263/10000000000) (imul_py (-4999497787/5000000000) (-9990668501/10000000000) pt147.2 hd8.1 (by norm_num)) (imul_px (-2892119/5000000000) (2892119/5000000000) pt147.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-266461977/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (274902423/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2501194953/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9984884263/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-47104287/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (194385447/10000000000) := imul_px (-47104287/5000000000) (194385447/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-707445051/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-132323289/400000000) := imul_px (-707445051/2000000000) (-132323289/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-135494027/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (853796063/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4293956897/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (769263791/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp151 rp152 h1 h2
  have hx9r : (1433139730566938989/32000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2871772522579604077/64000000000000000) := imul_nn (1433139730566938989/32000000000000000) (2871772522579604077/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (421121/524288) (466175/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1733/2048) (22527/524288) (by norm_num) hx9
  have hc9r : (6300559121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (434382241/625000000) := cos_encl2 _ (1733/2048) (isub (6300559121/10000000000) (434382241/625000000) (imul_nn (1324455647/2000000000) (3314198371/5000000000) pt150.1 hd9.1 (by norm_num)) (imul_px (-160859557/5000000000) (160859557/5000000000) pt150.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (7195900639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1943103707/2500000000) := sin_encl2 _ (1733/2048) (iadd (7195900639/10000000000) (1943103707/2500000000) (imul_nn (7480701919/10000000000) (1871903387/2500000000) pt150.2 hd9.1 (by norm_num)) (imul_px (-222501/7812500) (222501/7812500) pt150.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6300559121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (434382241/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (7195900639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1943103707/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (980409507/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2316706391/10000000000) := imul_nn (980409507/5000000000) (2316706391/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (17915691/80000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2590806179/10000000000) := imul_nn (17915691/80000000) (2590806179/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (21122887/125000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4024298517/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (204169321/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (8744916507/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp154 rp155 h1 h2
  have hx10r : (600744450761902399/12800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1504739358272191983/32000000000000000) := imul_nn (600744450761902399/12800000000000000) (1504739358272191983/32000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (193357/65536) (199283/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (6135/2048) (2963/65536) (by norm_num) hx10
  have hc10r : (-9959397057/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9817746791/10000000000) := cos_encl2 _ (6135/2048) (isub (-9959397057/10000000000) (-9817746791/10000000000) (imul_py (-9893627831/10000000000) (-9883516017/10000000000) pt153.1 hd10.1 (by norm_num)) (imul_px (-32884613/5000000000) (32884613/5000000000) pt153.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (502948213/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (237750061/1250000000) := sin_encl2 _ (6135/2048) (iadd (502948213/5000000000) (237750061/1250000000) (imul_nn (145320507/1000000000) (363672961/2500000000) pt153.2 hd10.1 (by norm_num)) (imul_nx (-111827161/2500000000) (111827161/2500000000) pt153.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-9959397057/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9817746791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (502948213/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (237750061/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1574719673/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-361136663/1250000000) := imul_px (-1574719673/5000000000) (-361136663/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (148003849/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (120293129/2000000000) := imul_nn (148003849/5000000000) (120293129/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (-729804193/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1135205213/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (682942597/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1168297769/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp157 rp158 h1 h2
  have hx11r : (3128054383364252653/64000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (3134049121548636741/64000000000000000) := imul_nn (3128054383364252653/64000000000000000) (3134049121548636741/64000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (641407/131072) (653697/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (5059/1024) (6145/131072) (by norm_num) hx11
  have hc11r : (450380117/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2717382841/10000000000) := cos_encl2 _ (5059/1024) (isub (450380117/2500000000) (2717382841/10000000000) (imul_nn (2258209413/10000000000) (282586737/1250000000) pt156.1 hd11.1 (by norm_num)) (imul_nx (-91337789/2000000000) (91337789/2000000000) pt156.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-9847099281/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-481220967/500000000) := sin_encl2 _ (5059/1024) (iadd (-9847099281/10000000000) (-481220967/500000000) (imul_py (-4870556003/5000000000) (-1946081323/2000000000) pt156.2 hd11.1 (by norm_num)) (imul_px (-4239491/400000000) (4239491/400000000) pt156.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (450380117/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2717382841/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-9847099281/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-481220967/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (787443/15625000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (409661043/5000000000) := imul_nn (787443/15625000) (409661043/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (-1484506673/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-1346184053/5000000000) := imul_px (-1484506673/5000000000) (-1346184053/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-477822433/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1954527299/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (241275789/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3327007023/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp160 rp161 h1 h2
  have hx12r : (6483121449294447367/128000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3247772991274083151/64000000000000000) := imul_nn (6483121449294447367/128000000000000000) (3247772991274083151/64000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (201273/524288) (252359/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (443/1024) (25543/524288) (by norm_num) hx12
  have hc12r : (8863686271/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4641485687/5000000000) := cos_encl2 _ (443/1024) (isub (8863686271/10000000000) (4641485687/5000000000) (imul_nn (2266985389/2500000000) (9078716089/10000000000) pt159.1 hd12.1 (by norm_num)) (imul_px (-40851057/2000000000) (40851057/2000000000) pt159.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (3745197801/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (926958543/2000000000) := sin_encl2 _ (443/1024) (iadd (3745197801/10000000000) (926958543/2000000000) (imul_nn (2093753729/5000000000) (2096241529/5000000000) pt159.2 hd12.1 (by norm_num)) (imul_px (-442309657/10000000000) (442309657/10000000000) pt159.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (8863686271/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (4641485687/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (3745197801/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (926958543/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (1183774783/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (2679764623/10000000000) := imul_nn (1183774783/5000000000) (2679764623/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (500183623/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (167243777/1250000000) := imul_nn (500183623/5000000000) (167243777/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (14119047/100000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2317145961/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (486077987/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3995982131/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp163 rp164 h1 h2
  have hx13r : (6691952873614702791/128000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (335238881020339601/6400000000000000) := imul_nn (6691952873614702791/128000000000000000) (335238881020339601/6400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2113149/1048576) (2218371/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2115/1024) (52611/1048576) (by norm_num) hx13
  have hc13r : (-5188690623/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-859902793/2000000000) := cos_encl2 _ (2115/1024) (isub (-5188690623/10000000000) (-859902793/2000000000) (imul_py (-4747089883/10000000000) (-948222941/2000000000) pt162.1 hd13.1 (by norm_num)) (imul_px (-22080037/500000000) (22080037/500000000) pt162.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (2138042607/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4519803753/5000000000) := sin_encl2 _ (2115/1024) (iadd (2138042607/2500000000) (4519803753/5000000000) (imul_nn (4395174887/5000000000) (27504463/31250000) pt162.2 hd13.1 (by norm_num)) (imul_nx (-119089673/5000000000) (119089673/5000000000) pt162.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5188690623/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-859902793/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (2138042607/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (4519803753/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-719542313/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-22012367/200000000) := imul_px (-719542313/5000000000) (-22012367/200000000) hp13 hc13 (by norm_num)
  have hi13 : (547310451/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1253568687/5000000000) := imul_nn (547310451/2500000000) (1253568687/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-13589963/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (883418393/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3525010837/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2624775409/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp166 rp167 h1 h2
  have hx14r : (86066257162047011/1600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (431155991226038833/8000000000000000) := imul_nn (86066257162047011/1600000000000000) (431155991226038833/8000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 8 (3697197/1048576) (3805651/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (7327/2048) (54227/1048576) (by norm_num) hx14
  have hc14r : (-2320679293/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2208438319/2500000000) := cos_encl2 _ (7327/2048) (isub (-2320679293/2500000000) (-2208438319/2500000000) (imul_py (-4532147841/5000000000) (-4526087383/5000000000) pt165.1 hd14.1 (by norm_num)) (imul_nx (-21842149/1000000000) (21842149/1000000000) pt165.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4692329149/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3749163087/10000000000) := sin_encl2 _ (7327/2048) (iadd (-4692329149/10000000000) (-3749163087/10000000000) (imul_py (-422357003/1000000000) (-2108961103/5000000000) pt165.2 hd14.1 (by norm_num)) (imul_nx (-468759119/10000000000) (468759119/10000000000) pt165.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-2320679293/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2208438319/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4692329149/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3749163087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-2480911857/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1087012333/5000000000) := imul_px (-2480911857/10000000000) (-1087012333/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-156759799/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-922685157/10000000000) := imul_px (-156759799/1250000000) (-922685157/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2508091783/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (679824453/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (2897971641/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (9576416479/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-679824453/10000000000) (313511473/2500000000) hM hS14 (by norm_num)
  have e2 := imul_nn (118137625177/10000000000) (195568380283/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-17366382999/5000000000) (-7609086331/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (41362517363/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (166386080851/10000000000) := iadd (41362517363/5000000000) (166386080851/10000000000) (iadd (29364450181/2500000000) (7872897047/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-51219936881/10000000000) (27766580003/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-59852603/125000000) (-2716848413/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-1097318593/625000000) (-6458796099/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (-3558549627/1000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (50111885731/10000000000) := isub (-3558549627/1000000000) (50111885731/10000000000) (isub (-12125772117/2500000000) (32554788243/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (509537031/5000000000) (1240455929/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-12805316081/5000000000) (-18806918551/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-245915581/100000000) (-8783231311/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5066487183/1000000000) (-44312737137/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (432508667/10000000000) (156759799/2500000000) hM hi14 (by norm_num)
  have hYI := isub (-25645955513/5000000000) (-11186311451/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4173186035157/10000000000) (-4156934204101/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1307/1024) hT h2s (by norm_num)
  have g1 := imul_nx (180745549893/2000000000) (1035330671609/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-1600664511/10000000000) (0) hwi hi14 (by norm_num)
  have hZ := iadd (451063542477/5000000000) (1035330671609/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-316655449/1000000000) (0) hwi hr14 (by norm_num)
  have g4 := imul_nx (191777074437/5000000000) (523350243249/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-526516797739/10000000000) (-191777074437/5000000000) g3 g4 (by norm_num)
  have hPR2 : (48439035057/5000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (184844542471/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-8173450963/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (14694956167/2000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (48439035057/5000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 14 σ t (1/2) (17/32) (1307/64) (2241951/8388608) (48439035057/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (2609/128) ≤ t) (h4 : t ≤ (1307/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2609/128) ≤ t ∧ t ≤ (1307/64) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp168 rp169 h1 h2
  have hx2r : (904210497039233763/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (452971682496505019/32000000000000000) := imul_nn (904210497039233763/64000000000000000) (452971682496505019/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (409447/262144) (416665/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3227/2048) (3609/262144) (by norm_num) hx2
  have hc2r : (-23317907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (88802939/10000000000) := cos_encl2 _ (3227/2048) (isub (-23317907/1250000000) (88802939/10000000000) (imul_py (-1954899/400000000) (-24433921/5000000000) pt129.1 hd2.1 (by norm_num)) (imul_px (-137670781/10000000000) (137670781/10000000000) pt129.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9998260059/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000276707/5000000000) := sin_encl2 _ (3227/2048) (iadd (9998260059/10000000000) (5000276707/5000000000) (imul_nn (9998932899/10000000000) (4999940287/5000000000) pt129.2 hd2.1 (by norm_num)) (imul_nx (-16821/250000000) (16821/250000000) pt129.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-23317907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (88802939/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9998260059/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5000276707/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-32269889/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (30723823/5000000000) := imul_px (-32269889/2500000000) (30723823/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1354019567/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3459966917/5000000000) := imul_nn (1354019567/2000000000) (3459966917/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2467730111/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5030723823/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1354019567/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3459966917/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp170 rp171 h1 h2
  have hx3r : (1433139730566333701/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1435886261290381693/64000000000000000) := imul_nn (1433139730566333701/64000000000000000) (1435886261290381693/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3715367/1048576) (3760857/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (7301/2048) (22745/1048576) (by norm_num) hx3
  have hc3r : (-4603147369/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2256481767/2500000000) := cos_encl2 _ (7301/2048) (isub (-4603147369/5000000000) (-2256481767/2500000000) (imul_py (-9117183343/10000000000) (-9115038463/10000000000) pt132.1 hd3.1 (by norm_num)) (imul_nx (-17822279/2000000000) (17822279/2000000000) pt132.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-134560077/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-781885693/2000000000) := sin_encl2 _ (7301/2048) (iadd (-134560077/312500000) (-781885693/2000000000) (imul_py (-4108158701/10000000000) (-1026798057/2500000000) pt132.2 hd3.1 (by norm_num)) (imul_nx (-197763763/10000000000) (197763763/10000000000) pt132.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4603147369/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2256481767/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-134560077/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-781885693/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5135873673/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-973063109/2000000000) := imul_px (-5135873673/10000000000) (-973063109/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1201062667/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1053664789/5000000000) := imul_px (-1201062667/5000000000) (-1053664789/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4735046771/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5196132101/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4367972501/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (150393883/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp172 rp173 h1 h2
  have hx4r : (1808420994079680711/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (90594336499242973/3200000000000000) := imul_nn (1808420994079680711/64000000000000000) (90594336499242973/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (3275503/1048576) (3332369/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (6453/2048) (28433/1048576) (by norm_num) hx4
  have hc4r : (-10002086839/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9993374641/10000000000) := cos_encl2 _ (6453/2048) (isub (-10002086839/10000000000) (-9993374641/10000000000) (imul_py (-9999568831/10000000000) (-9995892649/10000000000) pt135.1 hd4.1 (by norm_num)) (imul_nx (-314751/1250000000) (314751/1250000000) pt135.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-364007719/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7132779/400000000) := sin_encl2 _ (6453/2048) (iadd (-364007719/10000000000) (7132779/400000000) (imul_py (-11607649/1250000000) (-23206763/2500000000) pt135.2 hd4.1 (by norm_num)) (imul_nx (-271146527/10000000000) (271146527/10000000000) pt135.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-10002086839/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9993374641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-364007719/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (7132779/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1197254263/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-2290990507/5000000000) := imul_px (-1197254263/2500000000) (-2290990507/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-174287547/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (21344921/2500000000) := imul_px (-174287547/10000000000) (21344921/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (-53970281/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (614151087/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2096842477/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (244899197/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp174 rp175 h1 h2
  have hx5r : (4199023513538132703/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (210353535155253193/6400000000000000) := imul_nn (4199023513538132703/128000000000000000) (210353535155253193/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (728205/524288) (761203/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (2909/2048) (16499/524288) (by norm_num) hx5
  have hc5r : (593158053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (452335289/2500000000) := cos_encl2 _ (2909/2048) (isub (593158053/5000000000) (452335289/2500000000) (imul_nn (748728853/5000000000) (374549889/2500000000) pt138.1 hd5.1 (by norm_num)) (imul_px (-388927/12500000) (388927/12500000) pt138.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1967017977/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2483570079/2500000000) := sin_encl2 _ (2909/2048) (iadd (1967017977/2000000000) (2483570079/2500000000) (imul_nn (2470559311/2500000000) (9887132957/10000000000) pt138.2 hd5.1 (by norm_num)) (imul_px (-47147359/10000000000) (47147359/10000000000) pt138.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (593158053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (452335289/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1967017977/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2483570079/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (239883081/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (30778877/400000000) := imul_nn (239883081/5000000000) (30778877/400000000) hp5 hc5 (by norm_num)
  have hi5 : (1988737787/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4224825023/10000000000) := imul_nn (1988737787/5000000000) (4224825023/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (425795881/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (345905753/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (510697533/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9122808963/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp176 rp177 h1 h2
  have hx6r : (4674700455213558689/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (468365925256446223/12800000000000000) := imul_nn (4674700455213558689/128000000000000000) (468365925256446223/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (5353091/1048576) (5426557/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (10527/2048) (36733/1048576) (by norm_num) hx6
  have hc6r : (956732263/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4466975973/10000000000) := cos_encl2 _ (10527/2048) (isub (956732263/2500000000) (4466975973/10000000000) (imul_nn (4145679843/10000000000) (2074112591/5000000000) pt141.1 hd6.1 (by norm_num)) (imul_nx (-318750791/10000000000) (318750791/10000000000) pt141.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1848868251/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-357924901/400000000) := sin_encl2 _ (10527/2048) (iadd (-1848868251/2000000000) (-357924901/400000000) (imul_py (-284344483/312500000) (-2273360081/2500000000) pt141.2 hd6.1 (by norm_num)) (imul_px (-145317799/10000000000) (145317799/10000000000) pt141.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (956732263/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4466975973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1848868251/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-357924901/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1396819103/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (344866447/2000000000) := imul_nn (1396819103/10000000000) (344866447/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-892120067/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-3266041339/10000000000) := imul_px (-892120067/2500000000) (-3266041339/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (227826873/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3107955247/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (230134013/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (732095953/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp178 rp179 h1 h2
  have hx7r : (5076879578882874811/128000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (635826141204114657/16000000000000000) := imul_nn (5076879578882874811/128000000000000000) (635826141204114657/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2059273/1048576) (2139127/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1025/512) (39927/1048576) (by norm_num) hx7
  have hc7r : (-452514639/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191513209/500000000) := cos_encl2 _ (1025/512) (isub (-452514639/1000000000) (-191513209/500000000) (imul_py (-4179220133/10000000000) (-4176190437/10000000000) pt144.1 hd7.1 (by norm_num)) (imul_px (-345926257/10000000000) (345926257/10000000000) pt144.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2229777359/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (924396271/1000000000) := sin_encl2 _ (1025/512) (iadd (2229777359/2500000000) (924396271/1000000000) (imul_nn (9078243083/10000000000) (9084829063/10000000000) pt144.2 hd7.1 (by norm_num)) (imul_nx (-159133647/10000000000) (159133647/10000000000) pt144.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-452514639/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-191513209/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2229777359/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (924396271/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-804719373/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-320479993/2500000000) := imul_px (-804719373/5000000000) (-320479993/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2985064211/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (205484951/625000000) := imul_nn (2985064211/10000000000) (205484951/625000000) hp7 hs7 (by norm_num)
  have hS7 : (106588119/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (73041411/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (7587744471/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (228613171/250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp180 rp181 h1 h2
  have hx8r : (5425262982240252709/128000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2717830094976710189/64000000000000000) := imul_nn (5425262982240252709/128000000000000000) (2717830094976710189/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (2456683/524288) (2499477/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (605/128) (21397/524288) (by norm_num) hx8
  have hc8r : (-266461977/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (274902423/5000000000) := cos_encl2 _ (605/128) (isub (-266461977/10000000000) (274902423/5000000000) (imul_nn (70806209/5000000000) (141730451/10000000000) pt147.1 hd8.1 (by norm_num)) (imul_nx (-81614879/2000000000) (81614879/2000000000) pt147.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2501194953/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9984884263/10000000000) := sin_encl2 _ (605/128) (iadd (-2501194953/2500000000) (-9984884263/10000000000) (imul_py (-4999497787/5000000000) (-9990668501/10000000000) pt147.2 hd8.1 (by norm_num)) (imul_px (-2892119/5000000000) (2892119/5000000000) pt147.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-266461977/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (274902423/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2501194953/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9984884263/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-88281337/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (182155469/10000000000) := imul_px (-88281337/10000000000) (182155469/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1657338391/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-387493791/1250000000) := imul_px (-1657338391/5000000000) (-387493791/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (124894901/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (251023843/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4273067689/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (23611627/39062500) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp182 rp183 h1 h2
  have hx9r : (1433139730566938989/32000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2871772522579604077/64000000000000000) := imul_nn (1433139730566938989/32000000000000000) (2871772522579604077/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (421121/524288) (466175/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1733/2048) (22527/524288) (by norm_num) hx9
  have hc9r : (6300559121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (434382241/625000000) := cos_encl2 _ (1733/2048) (isub (6300559121/10000000000) (434382241/625000000) (imul_nn (1324455647/2000000000) (3314198371/5000000000) pt150.1 hd9.1 (by norm_num)) (imul_px (-160859557/5000000000) (160859557/5000000000) pt150.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (7195900639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1943103707/2500000000) := sin_encl2 _ (1733/2048) (iadd (7195900639/10000000000) (1943103707/2500000000) (imul_nn (7480701919/10000000000) (1871903387/2500000000) pt150.2 hd9.1 (by norm_num)) (imul_px (-222501/7812500) (222501/7812500) pt150.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6300559121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (434382241/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (7195900639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1943103707/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (915350509/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2162971907/10000000000) := imul_nn (915350509/5000000000) (2162971907/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (41817059/200000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2418882687/10000000000) := imul_nn (41817059/200000000) (2418882687/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1955595919/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4171162651/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6363920639/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (8463459199/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp184 rp185 h1 h2
  have hx10r : (600744450761902399/12800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1504739358272191983/32000000000000000) := imul_nn (600744450761902399/12800000000000000) (1504739358272191983/32000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (193357/65536) (199283/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (6135/2048) (2963/65536) (by norm_num) hx10
  have hc10r : (-9959397057/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9817746791/10000000000) := cos_encl2 _ (6135/2048) (isub (-9959397057/10000000000) (-9817746791/10000000000) (imul_py (-9893627831/10000000000) (-9883516017/10000000000) pt153.1 hd10.1 (by norm_num)) (imul_px (-32884613/5000000000) (32884613/5000000000) pt153.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (502948213/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (237750061/1250000000) := sin_encl2 _ (6135/2048) (iadd (502948213/5000000000) (237750061/1250000000) (imul_nn (145320507/1000000000) (363672961/2500000000) pt153.2 hd10.1 (by norm_num)) (imul_nx (-111827161/2500000000) (111827161/2500000000) pt153.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-9959397057/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9817746791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (502948213/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (237750061/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-2930780057/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-672127359/2500000000) := imul_px (-2930780057/10000000000) (-672127359/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (137728243/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (279853543/5000000000) := imul_nn (137728243/5000000000) (279853543/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (-487592069/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (296530643/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (53115017/80000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1804633257/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp186 rp187 h1 h2
  have hx11r : (3128054383364252653/64000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (3134049121548636741/64000000000000000) := imul_nn (3128054383364252653/64000000000000000) (3134049121548636741/64000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (641407/131072) (653697/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (5059/1024) (6145/131072) (by norm_num) hx11
  have hc11r : (450380117/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2717382841/10000000000) := cos_encl2 _ (5059/1024) (isub (450380117/2500000000) (2717382841/10000000000) (imul_nn (2258209413/10000000000) (282586737/1250000000) pt156.1 hd11.1 (by norm_num)) (imul_nx (-91337789/2000000000) (91337789/2000000000) pt156.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-9847099281/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-481220967/500000000) := sin_encl2 _ (5059/1024) (iadd (-9847099281/10000000000) (-481220967/500000000) (imul_py (-4870556003/5000000000) (-1946081323/2000000000) pt156.2 hd11.1 (by norm_num)) (imul_px (-4239491/400000000) (4239491/400000000) pt156.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (450380117/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2717382841/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-9847099281/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-481220967/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (467579653/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (152034163/2000000000) := imul_nn (467579653/10000000000) (152034163/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (-2754664293/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-1248995707/5000000000) := imul_px (-2754664293/10000000000) (-1248995707/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-101520897/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (224282403/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30349319/78125000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6525174871/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp188 rp189 h1 h2
  have hx12r : (6483121449294447367/128000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3247772991274083151/64000000000000000) := imul_nn (6483121449294447367/128000000000000000) (3247772991274083151/64000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (201273/524288) (252359/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (443/1024) (25543/524288) (by norm_num) hx12
  have hc12r : (8863686271/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4641485687/5000000000) := cos_encl2 _ (443/1024) (isub (8863686271/10000000000) (4641485687/5000000000) (imul_nn (2266985389/2500000000) (9078716089/10000000000) pt159.1 hd12.1 (by norm_num)) (imul_px (-40851057/2000000000) (40851057/2000000000) pt159.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (3745197801/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (926958543/2000000000) := sin_encl2 _ (443/1024) (iadd (3745197801/10000000000) (926958543/2000000000) (imul_nn (2093753729/5000000000) (2096241529/5000000000) pt159.2 hd12.1 (by norm_num)) (imul_px (-442309657/10000000000) (442309657/10000000000) pt159.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (8863686271/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (4641485687/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (3745197801/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (926958543/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (2190658511/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (1239773087/5000000000) := imul_nn (2190658511/10000000000) (1239773087/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (925624981/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (309496337/2500000000) := imul_nn (925624981/10000000000) (309496337/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (841527013/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1180592551/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4810337813/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7763160219/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp190 rp191 h1 h2
  have hx13r : (6691952873614702791/128000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (335238881020339601/6400000000000000) := imul_nn (6691952873614702791/128000000000000000) (335238881020339601/6400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2113149/1048576) (2218371/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2115/1024) (52611/1048576) (by norm_num) hx13
  have hc13r : (-5188690623/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-859902793/2000000000) := cos_encl2 _ (2115/1024) (isub (-5188690623/10000000000) (-859902793/2000000000) (imul_py (-4747089883/10000000000) (-948222941/2000000000) pt162.1 hd13.1 (by norm_num)) (imul_px (-22080037/500000000) (22080037/500000000) pt162.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (2138042607/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4519803753/5000000000) := sin_encl2 _ (2115/1024) (iadd (2138042607/2500000000) (4519803753/5000000000) (imul_nn (4395174887/5000000000) (27504463/31250000) pt162.2 hd13.1 (by norm_num)) (imul_nx (-119089673/5000000000) (119089673/5000000000) pt162.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5188690623/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-859902793/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (2138042607/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (4519803753/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-166029661/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-253960399/2500000000) := imul_px (-166029661/1250000000) (-253960399/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (2020612221/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (144626369/625000000) := imul_nn (2020612221/10000000000) (144626369/625000000) hp13 hs13 (by norm_num)
  have hS13 : (177408369/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (115829019/312500000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3415475017/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (10077182123/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-347487057/2000000000) (-77616161/5000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (139233973739/10000000000) (205794953669/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-2158385593/1250000000) (-3301485187/2500000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (12022945371/1000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (192433780599/10000000000) := iadd (12022945371/1000000000) (192433780599/10000000000) (iadd (68748269227/5000000000) (205639721347/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3616081521/5000000000) (75694263917/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-4723679121/10000000000) (-2988540639/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (26267958873/10000000000) (1880142797/625000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-19861581071/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (10829996833/2000000000) := isub (-19861581071/10000000000) (10829996833/2000000000) (isub (10220703681/10000000000) (40208971519/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (222215349/5000000000) (622611229/10000000000) hM hr13 (by norm_num)
  have u2 := imul_nn (8237152007/2000000000) (47256666071/10000000000) hT hi13 (by norm_num)
  have hY := iadd (41630190733/10000000000) (478792773/100000000) u1 u2 (by norm_num)
  have v1 := imul_px (-13562547933/5000000000) (-1035285439/500000000) hT hr13 (by norm_num)
  have v2 := imul_py (-135587221/1250000000) (-442008923/5000000000) hM hi13 (by norm_num)
  have hYI := isub (-1312053901/500000000) (-4905252753/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4173166503907/10000000000) (-4156914672851/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3184814453/2500000000) (1307/512) hT h2s (by norm_num)
  have g1 := imul_nx (42227668357/1000000000) (554295535953/10000000000) hw hr13 (by norm_num)
  have g2 := imul_nn (1287055001/5000000000) (5907083259/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (106212698393/2500000000) (140050654803/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-423829623/1250000000) (-647053399/5000000000) hwi hr13 (by norm_num)
  have g4 := imul_py (-241419967477/2500000000) (-839951258961/10000000000) hw hi13 (by norm_num)
  have hZI := isub (836560621977/10000000000) (96438576311/1000000000) g3 g4 (by norm_num)
  have hPR2 : (49506608791/5000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (10950607979/625000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1172126869/2500000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (14690496639/2000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (49506608791/5000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 13 σ t (17/32) (9/16) (1307/64) (4294749/16777216) (49506608791/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (651/32) ≤ t) (h4 : t ≤ (2609/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (651/32) ≤ t ∧ t ≤ (2609/128) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp192 rp193 h1 h2
  have hx2r : (225619407271959057/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (904210497041607953/64000000000000000) := imul_nn (225619407271959057/16000000000000000) (904210497041607953/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1609311/1048576) (1637793/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3171/2048) (14241/1048576) (by norm_num) hx2
  have hc2r : (8874673/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (180162237/5000000000) := cos_encl2 _ (3171/2048) (isub (8874673/1000000000) (180162237/5000000000) (imul_nn (224525247/10000000000) (224545957/10000000000) pt84.1 hd2.1 (by norm_num)) (imul_px (-135778517/10000000000) (135778517/10000000000) pt84.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9993506993/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000528259/10000000000) := sin_encl2 _ (3171/2048) (iadd (9993506993/10000000000) (10000528259/10000000000) (imul_nn (4998278307/5000000000) (4998739319/5000000000) pt84.2 hd2.1 (by norm_num)) (imul_px (-3049621/10000000000) (3049621/10000000000) pt84.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (8874673/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (180162237/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9993506993/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (10000528259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (359657/62500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (121992877/5000000000) := imul_nn (359657/62500000) (121992877/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (809998249/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (6771636677/10000000000) := imul_nn (809998249/1250000000) (6771636677/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (62859657/62500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5121992877/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (809998249/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (6771636677/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp194 rp195 h1 h2
  have hx3r : (357598299961166439/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2866279461137418391/128000000000000000) := imul_nn (357598299961166439/16000000000000000) (2866279461137418391/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (114699/32768) (116117/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (7213/2048) (709/32768) (by norm_num) hx3
  have hc3r : (-9365568453/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4601365211/5000000000) := cos_encl2 _ (7213/2048) (isub (-9365568453/10000000000) (-4601365211/5000000000) (imul_py (-4642618089/5000000000) (-9283062697/10000000000) pt87.1 hd3.1 (by norm_num)) (imul_nx (-3213291/400000000) (3213291/400000000) pt87.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-489204711/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3510959991/10000000000) := sin_encl2 _ (7213/2048) (iadd (-489204711/1250000000) (-3510959991/10000000000) (imul_py (-3712733377/10000000000) (-1855932151/5000000000) pt87.2 hd3.1 (by norm_num)) (imul_nx (-200904311/10000000000) (200904311/10000000000) pt87.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9365568453/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4601365211/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-489204711/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3510959991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-504839787/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4631437023/10000000000) := imul_px (-504839787/1000000000) (-4631437023/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-527399919/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-883476389/5000000000) := imul_px (-527399919/2500000000) (-883476389/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (20036589/40000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5612548731/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1092596579/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5004683899/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp196 rp197 h1 h2
  have hx4r : (451238814544220829/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (180842099408205751/6400000000000000) := imul_nn (451238814544220829/16000000000000000) (180842099408205751/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1609311/524288) (1637793/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (3171/1024) (14241/524288) (by norm_num) hx4
  have hc4r : (-1000211123/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9974035113/10000000000) := cos_encl2 _ (3171/1024) (isub (-1000211123/1000000000) (-9974035113/10000000000) (imul_py (-9989915823/10000000000) (-249655763/250000000) pt90.1 hd4.1 (by norm_num)) (imul_px (-12195407/10000000000) (12195407/10000000000) pt90.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (177461443/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (45020643/625000000) := sin_encl2 _ (3171/1024) (iadd (177461443/10000000000) (45020643/625000000) (imul_nn (8976261/200000000) (448978681/10000000000) pt90.2 hd4.1 (by norm_num)) (imul_nx (-271351607/10000000000) (271351607/10000000000) pt90.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-1000211123/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9974035113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (177461443/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (45020643/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-2292994869/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-4193563761/10000000000) := imul_px (-2292994869/5000000000) (-4193563761/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1865333/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (330273003/10000000000) := imul_nn (1865333/250000000) (330273003/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (52894689/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (141898497/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1111249909/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2667478451/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp198 rp199 h1 h2
  have hx5r : (1047744080993991717/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (419902351354288891/12800000000000000) := imul_nn (1047744080993991717/32000000000000000) (419902351354288891/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1390299/1048576) (1456421/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (695/512) (33061/1048576) (by norm_num) hx5
  have hc5r : (1808393701/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (606433561/2500000000) := cos_encl2 _ (695/512) (isub (1808393701/10000000000) (606433561/2500000000) (imul_nn (423307539/2000000000) (8470361/40000000) pt93.1 hd5.1 (by norm_num)) (imul_px (-154071997/5000000000) (154071997/5000000000) pt93.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1212699361/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1967997101/2000000000) := sin_encl2 _ (695/512) (iadd (1212699361/1250000000) (1967997101/2000000000) (imul_nn (1953672259/2000000000) (4886609549/5000000000) pt93.2 hd5.1 (by norm_num)) (imul_px (-66766407/10000000000) (66766407/10000000000) pt93.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1808393701/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (606433561/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1212699361/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1967997101/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (41334871/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (981008403/10000000000) := imul_nn (41334871/625000000) (981008403/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (709605079/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3979458379/10000000000) := imul_nn (709605079/2000000000) (3979458379/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (135564431/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2399993373/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7993025031/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9314415281/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp200 rp201 h1 h2
  have hx6r : (1166435414466855771/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (934940091043663501/25600000000000000) := imul_nn (1166435414466855771/32000000000000000) (934940091043663501/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (5279765/1048576) (5353451/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (649/128) (36843/1048576) (by norm_num) hx6
  have hc6r : (3172043427/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1916198071/5000000000) := cos_encl2 _ (649/128) (isub (3172043427/10000000000) (1916198071/5000000000) (imul_nn (350113853/1000000000) (3503301039/10000000000) pt96.1 hd6.1 (by norm_num)) (imul_nx (-329095103/10000000000) (329095103/10000000000) pt96.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9489355727/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4618694307/5000000000) := sin_encl2 _ (649/128) (iadd (-9489355727/10000000000) (-4618694307/5000000000) (imul_py (-9366262961/10000000000) (-468024069/500000000) pt96.2 hd6.1 (by norm_num)) (imul_px (-61546383/5000000000) (61546383/5000000000) pt96.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3172043427/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1916198071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9489355727/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4618694307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1035128791/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (34970393/250000000) := imul_nn (1035128791/10000000000) (34970393/250000000) hp6 hc6 (by norm_num)
  have hi6 : (-3463592873/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-3014424969/10000000000) := imul_px (-3463592873/10000000000) (-3014424969/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2119644239/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3798809093/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2264716079/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (787498789/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp202 rp203 h1 h2
  have hx7r : (1266787507034400729/32000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1269219894721909059/32000000000000000) := imul_nn (1266787507034400729/32000000000000000) (1269219894721909059/32000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (989617/524288) (1029711/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (493/256) (20047/524288) (by norm_num) hx7
  have hc7r : (-958572149/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3114695123/10000000000) := cos_encl2 _ (493/256) (isub (-958572149/2500000000) (-3114695123/10000000000) (imul_py (-695152457/2000000000) (-1736610717/5000000000) pt99.1 hd7.1 (by norm_num)) (imul_px (-358526311/10000000000) (358526311/10000000000) pt99.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (230919037/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (148584667/156250000) := sin_encl2 _ (493/256) (iadd (230919037/250000000) (148584667/156250000) (imul_nn (74957303/80000000) (9376517293/10000000000) pt99.2 hd7.1 (by norm_num)) (imul_nx (-26580279/2000000000) (26580279/2000000000) pt99.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-958572149/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3114695123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (230919037/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (148584667/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-256653603/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-9230581/100000000) := imul_px (-256653603/2000000000) (-9230581/100000000) hp7 hc7 (by norm_num)
  have hi7 : (34217103/125000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (63652657/200000000) := imul_nn (34217103/125000000) (63652657/200000000) hp7 hs7 (by norm_num)
  have hS7 : (26136757/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2875750993/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3633400199/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4741311581/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp204 rp205 h1 h2
  have hx8r : (1353716443632964551/32000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5425262982245016743/128000000000000000) := imul_nn (1353716443632964551/32000000000000000) (5425262982245016743/128000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (4827933/1048576) (4913379/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (9513/2048) (42723/1048576) (by norm_num) hx8
  have hc8r : (-539849509/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-266112213/10000000000) := cos_encl2 _ (9513/2048) (isub (-539849509/5000000000) (-266112213/10000000000) (imul_py (-336592499/5000000000) (-672626233/10000000000) pt102.1 hd8.1 (by norm_num)) (imul_nx (-20325701/500000000) (20325701/500000000) pt102.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-10004743503/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1988321153/2000000000) := sin_encl2 _ (9513/2048) (iadd (-10004743503/10000000000) (-1988321153/2000000000) (imul_py (-9977315369/10000000000) (-9969033899/10000000000) pt102.2 hd8.1 (by norm_num)) (imul_nx (-13714067/5000000000) (13714067/5000000000) pt102.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-539849509/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-266112213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-10004743503/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1988321153/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-167604173/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-72549309/10000000000) := imul_px (-167604173/5000000000) (-72549309/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-194132431/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-542069549/2000000000) := imul_px (-194132431/625000000) (-542069549/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (250583939/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (700800421/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2080340751/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6772275417/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp206 rp207 h1 h2
  have hx9r : (357598299961317471/8000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (5732558922272522599/128000000000000000) := imul_nn (357598299961317471/8000000000000000) (5732558922272522599/128000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (47001/65536) (52647/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (1557/2048) (2823/65536) (by norm_num) hx9
  have hc9r : (6943051553/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1885861677/2500000000) := cos_encl2 _ (1557/2048) (isub (6943051553/10000000000) (1885861677/2500000000) (imul_nn (7239887601/10000000000) (362330533/500000000) pt105.1 hd9.1 (by norm_num)) (imul_px (-18552253/625000000) (18552253/625000000) pt105.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (3286254809/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7203206457/10000000000) := sin_encl2 _ (1557/2048) (iadd (3286254809/5000000000) (7203206457/10000000000) (imul_nn (3442330721/5000000000) (6891054633/10000000000) pt105.2 hd9.1 (by norm_num)) (imul_px (-19509489/625000000) (19509489/625000000) pt105.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6943051553/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1885861677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (3286254809/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7203206457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (879262613/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2191838767/10000000000) := imul_nn (879262613/5000000000) (2191838767/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (332934989/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (65405559/312500000) := imul_nn (332934989/2000000000) (65405559/312500000) hp9 hs9 (by norm_num)
  have hS9 : (141230819/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4995040451/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5825356447/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1773050661/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp208 rp209 h1 h2
  have hx10r : (149898289553851461/3200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3003722253811896621/64000000000000000) := imul_nn (149898289553851461/3200000000000000) (3003722253811896621/64000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (1499805/524288) (1547107/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (5951/2048) (23651/524288) (by norm_num) hx10
  have hc10r : (-2457151723/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-960791043/1000000000) := cos_encl2 _ (5951/2048) (isub (-2457151723/2500000000) (-960791043/1000000000) (imul_py (-9723205283/10000000000) (-9713312039/10000000000) pt108.1 hd10.1 (by norm_num)) (imul_px (-105401609/10000000000) (105401609/10000000000) pt108.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1895512017/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2775130633/10000000000) := sin_encl2 _ (5951/2048) (iadd (1895512017/10000000000) (2775130633/10000000000) (imul_nn (2334132639/10000000000) (2336510011/10000000000) pt108.2 hd10.1 (by norm_num)) (imul_nx (-219310311/5000000000) (219310311/5000000000) pt108.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-2457151723/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-960791043/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1895512017/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2775130633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-672871579/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1139196481/5000000000) := imul_px (-672871579/2500000000) (-1139196481/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (449496409/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (759947591/10000000000) := imul_nn (449496409/10000000000) (759947591/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-107948303/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2716647489/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (784356607/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (37598441/39062500) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp210 rp211 h1 h2
  have hx11r : (780514911295564767/16000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6256108766733277167/128000000000000000) := imul_nn (780514911295564767/16000000000000000) (6256108766733277167/128000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (629119/131072) (641409/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (4963/1024) (6145/131072) (by norm_num) hx11
  have hc11r : (87279773/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (901739809/5000000000) := cos_encl2 _ (4963/1024) (isub (87279773/1000000000) (901739809/5000000000) (imul_nn (167175371/1250000000) (66943719/500000000) pt111.1 hd11.1 (by norm_num)) (imul_nx (-232302619/5000000000) (232302619/5000000000) pt111.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-9972735411/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2459076137/2500000000) := sin_encl2 _ (4963/1024) (iadd (-9972735411/10000000000) (-2459076137/2500000000) (imul_py (-9909965459/10000000000) (-19798149/20000000) pt111.2 hd11.1 (by norm_num)) (imul_px (-1961561/312500000) (1961561/312500000) pt111.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (87279773/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (901739809/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-9972735411/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2459076137/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (39000743/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (117022171/2500000000) := imul_nn (39000743/2000000000) (117022171/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (-129419943/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-2197663747/10000000000) := imul_px (-129419943/500000000) (-2197663747/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-236789497/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3184736173/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (921613499/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7427537149/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp212 rp213 h1 h2
  have hx12r : (1617674229011378013/32000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (6483121449299221837/128000000000000000) := imul_nn (1617674229011378013/32000000000000000) (6483121449299221837/128000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (75191/262144) (100681/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (687/2048) (12745/262144) (by norm_num) hx12
  have hc12r : (9271417009/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9602673533/10000000000) := cos_encl2 _ (687/2048) (isub (9271417009/10000000000) (9602673533/10000000000) (imul_nn (9431465291/10000000000) (9442625251/10000000000) pt114.1 hd12.1 (by norm_num)) (imul_px (-80024141/5000000000) (80024141/5000000000) pt114.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (56579173/200000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3751018381/10000000000) := sin_encl2 _ (687/2048) (iadd (56579173/200000000) (3751018381/10000000000) (imul_nn (657608639/2000000000) (822983459/2500000000) pt114.2 hd12.1 (by norm_num)) (imul_px (-91816909/2000000000) (91816909/2000000000) pt114.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (9271417009/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (9602673533/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (56579173/200000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3751018381/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (1961812549/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (1186650973/5000000000) := imul_nn (1961812549/10000000000) (1186650973/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (149650441/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (185412931/2000000000) := imul_nn (149650441/2500000000) (185412931/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (431255763/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (5558038119/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (53563197/125000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2088650451/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp214 rp215 h1 h2
  have hx13r : (1669782031706849949/32000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (669195287361947987/12800000000000000) := imul_nn (1669782031706849949/32000000000000000) (669195287361947987/12800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2008233/1048576) (2113367/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4025/2048) (52567/1048576) (by norm_num) hx13
  have hc13r : (-1076650083/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688080821/5000000000) := cos_encl2 _ (4025/2048) (isub (-1076650083/2500000000) (-1688080821/5000000000) (imul_py (-1921898021/5000000000) (-959741483/2500000000) pt117.1 hd13.1 (by norm_num)) (imul_px (-46280429/1000000000) (46280429/1000000000) pt117.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (9027454283/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4712223851/5000000000) := sin_encl2 _ (4025/2048) (iadd (9027454283/10000000000) (4712223851/5000000000) (imul_nn (9220150689/10000000000) (72123057/78125000) pt117.2 hd13.1 (by norm_num)) (imul_nx (-96348203/5000000000) (96348203/5000000000) pt117.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1076650083/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1688080821/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (9027454283/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (4712223851/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1017517169/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-339764729/5000000000) := imul_px (-1017517169/10000000000) (-339764729/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (181698087/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (445341411/2000000000) := imul_nn (181698087/1000000000) (445341411/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (707505883/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (4878508661/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (610203663/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (10581308859/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-106717377/500000000) (-132657353/5000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (124138307691/10000000000) (107838417239/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (-13227723197/10000000000) (-4416941477/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (54388118477/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (103288818409/5000000000) := iadd (54388118477/5000000000) (103288818409/5000000000) (iadd (122003960151/10000000000) (53852879943/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14393322807/10000000000) (99437727317/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-2314661313/5000000000) (-286032967/1250000000) hM hI13 (by norm_num)
  have f3 := icmul (2362075131/1000000000) (5789438343/2000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-3066401293/2500000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (80446298633/10000000000) := isub (-3066401293/2500000000) (80446298633/10000000000) (isub (16681586543/10000000000) (104067049943/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (127411773/5000000000) (222581881/5000000000) hM hr13 (by norm_num)
  have u2 := imul_nn (18482102287/5000000000) (9077310479/2000000000) hT hi13 (by norm_num)
  have hY := iadd (930475703/250000000) (45831716157/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2592482709/1250000000) (-13824177411/10000000000) hT hr13 (by norm_num)
  have v2 := imul_py (-974184337/10000000000) (-340683913/5000000000) hM hi13 (by norm_num)
  have hYI := isub (-10029246923/5000000000) (-6424996537/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2078662414551/5000000000) (-424017/1024) hm hsq (by norm_num)
  have hwi := imul_nn (651/256) (2609/512) hT h2s (by norm_num)
  have g1 := imul_nx (281378947453/10000000000) (423014939073/10000000000) hw hr13 (by norm_num)
  have g2 := imul_nn (4620525571/10000000000) (11346638099/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (2234370883/78125000) (108590394293/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2592482709/5000000000) (-54000693/312500000) hwi hr13 (by norm_num)
  have g4 := imul_py (-925714452689/10000000000) (-150474761241/2000000000) hw hi13 (by norm_num)
  have hZI := isub (747188840787/10000000000) (923986430513/10000000000) g3 g4 (by norm_num)
  have hPR2 : (8769370883/1000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (190752491843/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1050936579/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (12049816937/1250000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8769370883/1000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 13 σ t (9/16) (5/8) (2609/128) (990985/4194304) (8769370883/1000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (2609/128) ≤ t) (h4 : t ≤ (1307/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2609/128) ≤ t ∧ t ≤ (1307/64) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp192 rp193 h1 h2
  have hx2r : (904210497039233763/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (452971682496505019/32000000000000000) := imul_nn (904210497039233763/64000000000000000) (452971682496505019/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (409447/262144) (416665/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3227/2048) (3609/262144) (by norm_num) hx2
  have hc2r : (-23317907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (88802939/10000000000) := cos_encl2 _ (3227/2048) (isub (-23317907/1250000000) (88802939/10000000000) (imul_py (-1954899/400000000) (-24433921/5000000000) pt129.1 hd2.1 (by norm_num)) (imul_px (-137670781/10000000000) (137670781/10000000000) pt129.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9998260059/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000276707/5000000000) := sin_encl2 _ (3227/2048) (iadd (9998260059/10000000000) (5000276707/5000000000) (imul_nn (9998932899/10000000000) (4999940287/5000000000) pt129.2 hd2.1 (by norm_num)) (imul_nx (-16821/250000000) (16821/250000000) pt129.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-23317907/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (88802939/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9998260059/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5000276707/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-126313643/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (15032737/2500000000) := imul_px (-126313643/10000000000) (15032737/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (3241533987/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (677165371/1000000000) := imul_nn (3241533987/5000000000) (677165371/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (9873686357/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2515032737/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3241533987/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (677165371/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp194 rp195 h1 h2
  have hx3r : (1433139730566333701/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1435886261290381693/64000000000000000) := imul_nn (1433139730566333701/64000000000000000) (1435886261290381693/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3715367/1048576) (3760857/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (7301/2048) (22745/1048576) (by norm_num) hx3
  have hc3r : (-4603147369/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2256481767/2500000000) := cos_encl2 _ (7301/2048) (isub (-4603147369/5000000000) (-2256481767/2500000000) (imul_py (-9117183343/10000000000) (-9115038463/10000000000) pt132.1 hd3.1 (by norm_num)) (imul_nx (-17822279/2000000000) (17822279/2000000000) pt132.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-134560077/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-781885693/2000000000) := sin_encl2 _ (7301/2048) (iadd (-134560077/312500000) (-781885693/2000000000) (imul_py (-4108158701/10000000000) (-1026798057/2500000000) pt132.2 hd3.1 (by norm_num)) (imul_nx (-197763763/10000000000) (197763763/10000000000) pt132.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4603147369/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2256481767/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-134560077/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-781885693/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-198501731/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1135614401/2500000000) := imul_px (-198501731/400000000) (-1135614401/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-2321056101/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1967489093/10000000000) := imul_px (-2321056101/10000000000) (-1967489093/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2455571541/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (43106823/78125000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4162011873/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4804164617/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp196 rp197 h1 h2
  have hx4r : (1808420994079680711/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (90594336499242973/3200000000000000) := imul_nn (1808420994079680711/64000000000000000) (90594336499242973/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (3275503/1048576) (3332369/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (6453/2048) (28433/1048576) (by norm_num) hx4
  have hc4r : (-10002086839/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9993374641/10000000000) := cos_encl2 _ (6453/2048) (isub (-10002086839/10000000000) (-9993374641/10000000000) (imul_py (-9999568831/10000000000) (-9995892649/10000000000) pt135.1 hd4.1 (by norm_num)) (imul_nx (-314751/1250000000) (314751/1250000000) pt135.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-364007719/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7132779/400000000) := sin_encl2 _ (6453/2048) (iadd (-364007719/10000000000) (7132779/400000000) (imul_py (-11607649/1250000000) (-23206763/2500000000) pt135.2 hd4.1 (by norm_num)) (imul_nx (-271146527/10000000000) (271146527/10000000000) pt135.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-10002086839/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9993374641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-364007719/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (7132779/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-917195711/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1050423757/2500000000) := imul_px (-917195711/2000000000) (-1050423757/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-166898331/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (81759867/10000000000) := imul_px (-166898331/10000000000) (81759867/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (325164527/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (328994579/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1997556771/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1221481121/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp198 rp199 h1 h2
  have hx5r : (4199023513538132703/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (210353535155253193/6400000000000000) := imul_nn (4199023513538132703/128000000000000000) (210353535155253193/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (728205/524288) (761203/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (2909/2048) (16499/524288) (by norm_num) hx5
  have hc5r : (593158053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (452335289/2500000000) := cos_encl2 _ (2909/2048) (isub (593158053/5000000000) (452335289/2500000000) (imul_nn (748728853/5000000000) (374549889/2500000000) pt138.1 hd5.1 (by norm_num)) (imul_px (-388927/12500000) (388927/12500000) pt138.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1967017977/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2483570079/2500000000) := sin_encl2 _ (2909/2048) (iadd (1967017977/2000000000) (2483570079/2500000000) (imul_nn (2470559311/2500000000) (9887132957/10000000000) pt138.2 hd5.1 (by norm_num)) (imul_px (-47147359/10000000000) (47147359/10000000000) pt138.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (593158053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (452335289/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1967017977/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2483570079/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (108463601/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (731728499/10000000000) := imul_nn (108463601/2500000000) (731728499/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3596846609/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1004398203/2500000000) := imul_nn (3596846609/10000000000) (1004398203/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (759018931/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (409541363/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7591960151/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (556469831/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp200 rp201 h1 h2
  have hx6r : (4674700455213558689/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (468365925256446223/12800000000000000) := imul_nn (4674700455213558689/128000000000000000) (468365925256446223/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (5353091/1048576) (5426557/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (10527/2048) (36733/1048576) (by norm_num) hx6
  have hc6r : (956732263/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4466975973/10000000000) := cos_encl2 _ (10527/2048) (isub (956732263/2500000000) (4466975973/10000000000) (imul_nn (4145679843/10000000000) (2074112591/5000000000) pt141.1 hd6.1 (by norm_num)) (imul_nx (-318750791/10000000000) (318750791/10000000000) pt141.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1848868251/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-357924901/400000000) := sin_encl2 _ (10527/2048) (iadd (-1848868251/2000000000) (-357924901/400000000) (imul_py (-284344483/312500000) (-2273360081/2500000000) pt141.2 hd6.1 (by norm_num)) (imul_px (-145317799/10000000000) (145317799/10000000000) pt141.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (956732263/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4466975973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1848868251/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-357924901/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (624418381/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1630435889/10000000000) := imul_nn (624418381/5000000000) (1630435889/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1687081579/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-365003643/1250000000) := imul_px (-1687081579/5000000000) (-365003643/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2007855693/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (229883919/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4217796993/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (747936019/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp202 rp203 h1 h2
  have hx7r : (5076879578882874811/128000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (635826141204114657/16000000000000000) := imul_nn (5076879578882874811/128000000000000000) (635826141204114657/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2059273/1048576) (2139127/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1025/512) (39927/1048576) (by norm_num) hx7
  have hc7r : (-452514639/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191513209/500000000) := cos_encl2 _ (1025/512) (isub (-452514639/1000000000) (-191513209/500000000) (imul_py (-4179220133/10000000000) (-4176190437/10000000000) pt144.1 hd7.1 (by norm_num)) (imul_px (-345926257/10000000000) (345926257/10000000000) pt144.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2229777359/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (924396271/1000000000) := sin_encl2 _ (1025/512) (iadd (2229777359/2500000000) (924396271/1000000000) (imul_nn (9078243083/10000000000) (9084829063/10000000000) pt144.2 hd7.1 (by norm_num)) (imul_nx (-159133647/10000000000) (159133647/10000000000) pt144.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-452514639/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-191513209/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2229777359/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (924396271/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-757242899/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-283780293/2500000000) := imul_px (-757242899/5000000000) (-283780293/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (13216151/50000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (773447367/2500000000) := imul_nn (13216151/50000000) (773447367/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (98673979/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (635755383/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6861027193/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (453863881/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp204 rp205 h1 h2
  have hx8r : (5425262982240252709/128000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2717830094976710189/64000000000000000) := imul_nn (5425262982240252709/128000000000000000) (2717830094976710189/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (2456683/524288) (2499477/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (605/128) (21397/524288) (by norm_num) hx8
  have hc8r : (-266461977/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (274902423/5000000000) := cos_encl2 _ (605/128) (isub (-266461977/10000000000) (274902423/5000000000) (imul_nn (70806209/5000000000) (141730451/10000000000) pt147.1 hd8.1 (by norm_num)) (imul_nx (-81614879/2000000000) (81614879/2000000000) pt147.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2501194953/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9984884263/10000000000) := sin_encl2 _ (605/128) (iadd (-2501194953/2500000000) (-9984884263/10000000000) (imul_py (-4999497787/5000000000) (-9990668501/10000000000) pt147.2 hd8.1 (by norm_num)) (imul_px (-2892119/5000000000) (2892119/5000000000) pt147.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-266461977/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (274902423/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2501194953/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9984884263/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-82727017/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (170694953/10000000000) := imul_px (-82727017/10000000000) (170694953/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-3106130169/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2722146621/10000000000) := imul_px (-3106130169/10000000000) (-2722146621/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (205321439/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (542743297/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29335133/78125000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6355130999/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp206 rp207 h1 h2
  have hx9r : (1433139730566938989/32000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2871772522579604077/64000000000000000) := imul_nn (1433139730566938989/32000000000000000) (2871772522579604077/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (421121/524288) (466175/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1733/2048) (22527/524288) (by norm_num) hx9
  have hc9r : (6300559121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (434382241/625000000) := cos_encl2 _ (1733/2048) (isub (6300559121/10000000000) (434382241/625000000) (imul_nn (1324455647/2000000000) (3314198371/5000000000) pt150.1 hd9.1 (by norm_num)) (imul_px (-160859557/5000000000) (160859557/5000000000) pt150.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (7195900639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1943103707/2500000000) := sin_encl2 _ (1733/2048) (iadd (7195900639/10000000000) (1943103707/2500000000) (imul_nn (7480701919/10000000000) (1871903387/2500000000) pt150.2 hd9.1 (by norm_num)) (imul_px (-222501/7812500) (222501/7812500) pt150.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6300559121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (434382241/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (7195900639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1943103707/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1595795749/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2019439383/10000000000) := imul_nn (1595795749/10000000000) (2019439383/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1822566447/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (564592049/2500000000) := imul_nn (1822566447/10000000000) (564592049/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (2006438627/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1183288967/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5577463471/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1722699839/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp208 rp209 h1 h2
  have hx10r : (600744450761902399/12800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1504739358272191983/32000000000000000) := imul_nn (600744450761902399/12800000000000000) (1504739358272191983/32000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (193357/65536) (199283/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (6135/2048) (2963/65536) (by norm_num) hx10
  have hc10r : (-9959397057/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9817746791/10000000000) := cos_encl2 _ (6135/2048) (isub (-9959397057/10000000000) (-9817746791/10000000000) (imul_py (-9893627831/10000000000) (-9883516017/10000000000) pt153.1 hd10.1 (by norm_num)) (imul_px (-32884613/5000000000) (32884613/5000000000) pt153.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (502948213/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (237750061/1250000000) := sin_encl2 _ (6135/2048) (iadd (502948213/5000000000) (237750061/1250000000) (imul_nn (145320507/1000000000) (363672961/2500000000) pt153.2 hd10.1 (by norm_num)) (imul_nx (-111827161/2500000000) (111827161/2500000000) pt153.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-9959397057/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9817746791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (502948213/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (237750061/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-2727302169/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2328152969/10000000000) := imul_px (-2727302169/10000000000) (-2328152969/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (11926773/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (520847801/10000000000) := imul_nn (11926773/500000000) (520847801/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-360431771/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2405002899/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (5815998931/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2283586749/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp210 rp211 h1 h2
  have hx11r : (3128054383364252653/64000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (3134049121548636741/64000000000000000) := imul_nn (3128054383364252653/64000000000000000) (3134049121548636741/64000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (641407/131072) (653697/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (5059/1024) (6145/131072) (by norm_num) hx11
  have hc11r : (450380117/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2717382841/10000000000) := cos_encl2 _ (5059/1024) (isub (450380117/2500000000) (2717382841/10000000000) (imul_nn (2258209413/10000000000) (282586737/1250000000) pt156.1 hd11.1 (by norm_num)) (imul_nx (-91337789/2000000000) (91337789/2000000000) pt156.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-9847099281/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-481220967/500000000) := sin_encl2 _ (5059/1024) (iadd (-9847099281/10000000000) (-481220967/500000000) (imul_py (-4870556003/5000000000) (-1946081323/2000000000) pt156.2 hd11.1 (by norm_num)) (imul_px (-4239491/400000000) (4239491/400000000) pt156.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (450380117/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2717382841/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-9847099281/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-481220967/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (402502403/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (705290009/10000000000) := imul_nn (402502403/10000000000) (705290009/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-319473789/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-1075161783/5000000000) := imul_px (-319473789/1250000000) (-1075161783/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-318361139/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (777573227/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3260208619/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (698402343/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp212 rp213 h1 h2
  have hx12r : (6483121449294447367/128000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3247772991274083151/64000000000000000) := imul_nn (6483121449294447367/128000000000000000) (3247772991274083151/64000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (201273/524288) (252359/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (443/1024) (25543/524288) (by norm_num) hx12
  have hc12r : (8863686271/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4641485687/5000000000) := cos_encl2 _ (443/1024) (isub (8863686271/10000000000) (4641485687/5000000000) (imul_nn (2266985389/2500000000) (9078716089/10000000000) pt159.1 hd12.1 (by norm_num)) (imul_px (-40851057/2000000000) (40851057/2000000000) pt159.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (3745197801/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (926958543/2000000000) := sin_encl2 _ (443/1024) (iadd (3745197801/10000000000) (926958543/2000000000) (imul_nn (2093753729/5000000000) (2096241529/5000000000) pt159.2 hd12.1 (by norm_num)) (imul_px (-442309657/10000000000) (442309657/10000000000) pt159.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (8863686271/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (4641485687/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (3745197801/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (926958543/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (1875537573/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (1147143759/5000000000) := imul_nn (1875537573/10000000000) (1147143759/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (396238031/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1145489591/10000000000) := imul_nn (396238031/5000000000) (1145489591/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (778588217/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2702290213/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4052684681/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8129513021/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp214 rp215 h1 h2
  have hx13r : (6691952873614702791/128000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (335238881020339601/6400000000000000) := imul_nn (6691952873614702791/128000000000000000) (335238881020339601/6400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2113149/1048576) (2218371/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2115/1024) (52611/1048576) (by norm_num) hx13
  have hc13r : (-5188690623/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-859902793/2000000000) := cos_encl2 _ (2115/1024) (isub (-5188690623/10000000000) (-859902793/2000000000) (imul_py (-4747089883/10000000000) (-948222941/2000000000) pt162.1 hd13.1 (by norm_num)) (imul_px (-22080037/500000000) (22080037/500000000) pt162.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (2138042607/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4519803753/5000000000) := sin_encl2 _ (2115/1024) (iadd (2138042607/2500000000) (4519803753/5000000000) (imul_nn (4395174887/5000000000) (27504463/31250000) pt162.2 hd13.1 (by norm_num)) (imul_nx (-119089673/5000000000) (119089673/5000000000) pt162.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5188690623/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-859902793/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (2138042607/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (4519803753/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-38310249/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-54085947/625000000) := imul_px (-38310249/312500000) (-54085947/625000000) hp13 hc13 (by norm_num)
  have hi13 : (344263833/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (533945289/2500000000) := imul_nn (344263833/2000000000) (533945289/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (165624233/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (2269602637/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2887001923/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (10265294177/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp216 rp217 h1 h2
  have hx14r : (86066257162047011/1600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (431155991226038833/8000000000000000) := imul_nn (86066257162047011/1600000000000000) (431155991226038833/8000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 8 (3697197/1048576) (3805651/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (7327/2048) (54227/1048576) (by norm_num) hx14
  have hc14r : (-2320679293/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2208438319/2500000000) := cos_encl2 _ (7327/2048) (isub (-2320679293/2500000000) (-2208438319/2500000000) (imul_py (-4532147841/5000000000) (-4526087383/5000000000) pt165.1 hd14.1 (by norm_num)) (imul_nx (-21842149/1000000000) (21842149/1000000000) pt165.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4692329149/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3749163087/10000000000) := sin_encl2 _ (7327/2048) (iadd (-4692329149/10000000000) (-3749163087/10000000000) (imul_py (-422357003/1000000000) (-2108961103/5000000000) pt165.2 hd14.1 (by norm_num)) (imul_nx (-468759119/10000000000) (468759119/10000000000) pt165.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-2320679293/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2208438319/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4692329149/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3749163087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-1051836941/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-21218999/125000000) := imul_px (-1051836941/5000000000) (-21218999/125000000) hp14 hc14 (by norm_num)
  have hi14 : (-42535521/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-720450167/10000000000) := imul_px (-42535521/400000000) (-720450167/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-221553177/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1420842677/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (4710615821/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (954484401/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-1243237343/10000000000) (19385903/250000000) hM hS14 (by norm_num)
  have e2 := imul_nn (48007799519/5000000000) (194923611267/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-7362858587/2500000000) (-148532993/62500000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (65320927347/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (171933768507/10000000000) := iadd (65320927347/10000000000) (171933768507/10000000000) (iadd (18954472339/2000000000) (195699047387/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-36196250293/10000000000) (58032543089/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-835173851/2000000000) (-441620233/2500000000) hM hI14 (by norm_num)
  have f3 := icmul (-297748647/200000000) (-5043151169/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (-24343467023/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (38547922347/5000000000) := isub (-24343467023/10000000000) (38547922347/5000000000) (isub (-34429769361/10000000000) (7776051543/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (63656997/1000000000) (230089331/2500000000) hM hr14 (by norm_num)
  have u2 := imul_px (-5429094331/2500000000) (-14684800669/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-10539903677/5000000000) (-2752888669/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-42960965059/10000000000) (-8650057561/2500000000) hT hr14 (by norm_num)
  have v2 := imul_nx (67542203/2500000000) (465232261/10000000000) hM hi14 (by norm_num)
  have hYI := isub (-1085654933/250000000) (-2179399941/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4173264160157/10000000000) (-4156699829101/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2609/1024) (1307/256) hT h2s (by norm_num)
  have g1 := imul_nx (141121615227/2000000000) (877918681641/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-5429094331/10000000000) (-1835600083/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (175044745451/2500000000) (438041540779/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2148048253/2000000000) (-216251439/500000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (74867377151/2500000000) (110944978327/2500000000) hw hi14 (by norm_num)
  have hZI := isub (-454520154573/10000000000) (-37974317173/1250000000) g3 g4 (by norm_num)
  have hPR2 : (76370881053/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (11730528277/625000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-4806872303/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (97000642537/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (76370881053/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 14 σ t (9/16) (5/8) (1307/64) (3802097/16777216) (76370881053/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

end RB2_GX_c5
end EM

#print axioms EM.RB2_GX_c5.tile0
#print axioms EM.RB2_GX_c5.tile1
#print axioms EM.RB2_GX_c5.tile2
#print axioms EM.RB2_GX_c5.tile3
#print axioms EM.RB2_GX_c5.tile4
#print axioms EM.RB2_GX_c5.tile5
#print axioms EM.RB2_GX_c5.tile6
#print axioms EM.RB2_GX_c5.tile7
