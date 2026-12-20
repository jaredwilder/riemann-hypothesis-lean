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
namespace RB2_GX_c6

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

theorem logb17 : (708303336013819/250000000000000) ≤ Real.log (((17:ℕ)):ℝ) ∧ Real.log (((17:ℕ)):ℝ) ≤ (2833213344057111/1000000000000000) :=
  log_next 16 (by norm_num) 40 (1386294361119421/500000000000000) (693147180560169/250000000000000) (708303336013819/250000000000000) (2833213344057111/1000000000000000) logb16.1 logb16.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-158687027/5000000000) ≤ Real.cos (1641/1024) ∧ Real.cos (1641/1024) ≤ (-317374053/10000000000)) ∧ ((624685151/625000000) ≤ Real.sin (1641/1024) ∧ Real.sin (1641/1024) ≤ (9994962417/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4467247083/5000000000) ≤ Real.cos (1847/512) ∧ Real.cos (1847/512) ≤ (-1786898833/2000000000)) ∧ ((-561454779/1250000000) ≤ Real.sin (1847/512) ∧ Real.sin (1847/512) ≤ (-4491638231/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-9979854743/10000000000) ≤ Real.cos (1641/512) ∧ Real.cos (1641/512) ≤ (-4989927371/5000000000)) ∧ ((-634428347/10000000000) ≤ Real.sin (1641/512) ∧ Real.sin (1641/512) ≤ (-317214173/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((174573337/2000000000) ≤ Real.cos (1519/1024) ∧ Real.cos (1519/1024) ≤ (436433343/5000000000)) ∧ ((2490458087/2500000000) ≤ Real.sin (1519/1024) ∧ Real.sin (1519/1024) ≤ (9961832349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((2386466597/5000000000) ≤ Real.cos (5335/1024) ∧ Real.cos (5335/1024) ≤ (954586639/2000000000)) ∧ ((-8787440397/10000000000) ≤ Real.sin (5335/1024) ∧ Real.sin (5335/1024) ≤ (-2196860099/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4858441221/10000000000) ≤ Real.cos (133/64) ∧ Real.cos (133/64) ≤ (-242922061/500000000)) ∧ ((8740454731/10000000000) ≤ Real.sin (133/64) ∧ Real.sin (133/64) ≤ (2185113683/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((475421721/5000000000) ≤ Real.cos (4923/1024) ∧ Real.cos (4923/1024) ≤ (950843443/10000000000)) ∧ ((-4977346099/5000000000) ≤ Real.sin (4923/1024) ∧ Real.sin (4923/1024) ≤ (-9954692197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 17 32 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 16 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((5961260551/10000000000) ≤ Real.cos (1909/2048) ∧ Real.cos (1909/2048) ≤ (745157569/1250000000)) ∧ ((4014454279/5000000000) ≤ Real.sin (1909/2048) ∧ Real.sin (1909/2048) ≤ (8028908559/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 17 32 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 16 32 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-9984516517/10000000000) ≤ Real.cos (395/128) ∧ Real.cos (395/128) ≤ (-2496129129/2500000000)) ∧ ((556264261/10000000000) ≤ Real.sin (395/128) ∧ Real.sin (395/128) ≤ (278132131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 17 32 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 16 32 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((3162658579/10000000000) ≤ Real.cos (5155/1024) ∧ Real.cos (5155/1024) ≤ (158132929/500000000)) ∧ ((-9486705999/10000000000) ≤ Real.sin (5155/1024) ∧ Real.sin (5155/1024) ≤ (-4743352999/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 17 32 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 16 32 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((8631623103/10000000000) ≤ Real.cos (271/512) ∧ Real.cos (271/512) ≤ (134869111/156250000)) ∧ ((100985311/200000000) ≤ Real.sin (271/512) ∧ Real.sin (271/512) ≤ (5049265551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 17 32 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 16 32 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1400714941/2500000000) ≤ Real.cos (4435/2048) ∧ Real.cos (4435/2048) ≤ (-5602859763/10000000000)) ∧ ((4141496181/5000000000) ≤ Real.sin (4435/2048) ∧ Real.sin (4435/2048) ≤ (8282992363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 17 32 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 16 32 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-8581857337/10000000000) ≤ Real.cos (3769/1024) ∧ Real.cos (3769/1024) ≤ (-1072732167/1250000000)) ∧ ((-1026678619/2000000000) ≤ Real.sin (3769/1024) ∧ Real.sin (3769/1024) ≤ (-2566696547/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 17 32 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 16 32 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((461829059/1250000000) ≤ Real.cos (5213/1024) ∧ Real.cos (5213/1024) ≤ (3694632473/10000000000)) ∧ ((-4646226719/5000000000) ≤ Real.sin (5213/1024) ∧ Real.sin (5213/1024) ≤ (-9292453437/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 17 32 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 16 32 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 18 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 17 32 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 18 32 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 17 32 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 18 32 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 17 32 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 18 32 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 17 32 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 18 32 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 17 32 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 18 32 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 17 32 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 18 32 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 17 32 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt68 : ((-2342587/40000000) ≤ Real.cos (3337/2048) ∧ Real.cos (3337/2048) ≤ (-585646749/10000000000)) ∧ ((2495709041/2500000000) ≤ Real.sin (3337/2048) ∧ Real.sin (3337/2048) ≤ (1996567233/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-8733306801/10000000000) ≤ Real.cos (1869/512) ∧ Real.cos (1869/512) ≤ (-21833267/25000000)) ∧ ((-4871278307/10000000000) ≤ Real.sin (1869/512) ∧ Real.sin (1869/512) ≤ (-2435639153/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-1986166291/2000000000) ≤ Real.cos (6675/2048) ∧ Real.cos (6675/2048) ≤ (-4965415727/5000000000)) ∧ ((-1174132289/10000000000) ≤ Real.sin (6675/2048) ∧ Real.sin (6675/2048) ≤ (-18345817/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((248953169/10000000000) ≤ Real.cos (1583/1024) ∧ Real.cos (1583/1024) ≤ (24895317/1000000000)) ∧ ((1999380127/2000000000) ≤ Real.sin (1583/1024) ∧ Real.sin (1583/1024) ≤ (2499225159/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((336156103/625000000) ≤ Real.cos (5407/1024) ∧ Real.cos (5407/1024) ≤ (5378497649/10000000000)) ∧ ((-8430407051/10000000000) ≤ Real.sin (5407/1024) ∧ Real.sin (5407/1024) ≤ (-168608141/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((-1101082191/2000000000) ≤ Real.cos (4411/2048) ∧ Real.cos (4411/2048) ≤ (-2752705477/5000000000)) ∧ ((834808063/1000000000) ≤ Real.sin (4411/2048) ∧ Real.sin (4411/2048) ≤ (8348080631/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((1753712943/10000000000) ≤ Real.cos (2503/512) ∧ Real.cos (2503/512) ≤ (109607059/625000000)) ∧ ((-9845023663/10000000000) ≤ Real.sin (2503/512) ∧ Real.sin (2503/512) ≤ (-4922511831/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((210005041/400000000) ≤ Real.cos (2085/2048) ∧ Real.cos (2085/2048) ≤ (2625063013/5000000000)) ∧ ((340437781/400000000) ≤ Real.sin (2085/2048) ∧ Real.sin (2085/2048) ≤ (4255472263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-9994156269/10000000000) ≤ Real.cos (813/256) ∧ Real.cos (813/256) ≤ (-2498539067/2500000000)) ∧ ((-170909683/5000000000) ≤ Real.sin (813/256) ∧ Real.sin (813/256) ≤ (-68363873/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((4036846813/10000000000) ≤ Real.cos (5251/1024) ∧ Real.cos (5251/1024) ≤ (2018423407/5000000000)) ∧ ((-9148981791/10000000000) ≤ Real.sin (5251/1024) ∧ Real.sin (5251/1024) ≤ (-914898179/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((1012631467/1250000000) ≤ Real.cos (1283/2048) ∧ Real.cos (1283/2048) ≤ (8101051737/10000000000)) ∧ ((586284579/1000000000) ≤ Real.sin (1283/2048) ∧ Real.sin (1283/2048) ≤ (5862845791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-1281257691/2000000000) ≤ Real.cos (4641/2048) ∧ Real.cos (4641/2048) ≤ (-3203144227/5000000000)) ∧ ((7678506901/10000000000) ≤ Real.sin (4641/2048) ∧ Real.sin (4641/2048) ≤ (3839253451/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-2002101567/2500000000) ≤ Real.cos (7749/2048) ∧ Real.cos (7749/2048) ≤ (-8008406267/10000000000)) ∧ ((-1197755051/2000000000) ≤ Real.sin (7749/2048) ∧ Real.sin (7749/2048) ≤ (-2994387627/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((2328335863/5000000000) ≤ Real.cos (10643/2048) ∧ Real.cos (10643/2048) ≤ (4656671727/10000000000)) ∧ ((-4424799669/5000000000) ≤ Real.sin (10643/2048) ∧ Real.sin (10643/2048) ≤ (-8849599337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((9724324223/10000000000) ≤ Real.cos (241/1024) ∧ Real.cos (241/1024) ≤ (75971283/78125000)) ∧ ((1165924353/5000000000) ≤ Real.sin (241/1024) ∧ Real.sin (241/1024) ≤ (2331848707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp83 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 17 32 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 16 32 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt85 : ((936082963/10000000000) ≤ Real.cos (3025/2048) ∧ Real.cos (3025/2048) ≤ (234020741/2500000000)) ∧ ((4978045517/5000000000) ≤ Real.sin (3025/2048) ∧ Real.sin (3025/2048) ≤ (1991218207/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp86 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 17 32 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 16 32 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 18 32 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 17 32 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 10 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 9 16 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 10 16 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 9 16 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 10 16 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 9 16 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 10 16 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 9 16 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 10 16 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 9 16 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 10 16 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 9 16 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 10 16 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 9 16 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 15 (by norm_num) (5/8) 10 16 (3087895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 9 16 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt118 : ((1983904539/2000000000) ≤ Real.cos (65/512) ∧ Real.cos (65/512) ≤ (1239940337/1250000000)) ∧ ((316530951/2500000000) ≤ Real.sin (65/512) ∧ Real.sin (65/512) ≤ (253224761/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp119 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 16 (by norm_num) (5/8) 10 16 (1482909/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((16:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 16 (by norm_num) (9/16) 9 16 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 19 32 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 18 32 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 19 32 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 18 32 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 19 32 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 18 32 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 19 32 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 18 32 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 19 32 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 18 32 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 19 32 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 18 32 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 19 32 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 18 32 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 19 32 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 18 32 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 19 32 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 18 32 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 19 32 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 18 32 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 19 32 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 18 32 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 20 32 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 19 32 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 20 32 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 19 32 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 20 32 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 19 32 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 20 32 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 19 32 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 20 32 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 19 32 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 20 32 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 19 32 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 20 32 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 19 32 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 20 32 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 19 32 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 20 32 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 19 32 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 20 32 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 19 32 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt171 : ((1756899/200000000) ≤ Real.cos (3199/2048) ∧ Real.cos (3199/2048) ≤ (87844951/10000000000)) ∧ ((1999922831/2000000000) ≤ Real.sin (3199/2048) ∧ Real.sin (3199/2048) ≤ (2499903539/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp172 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 11 16 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 10 16 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt174 : ((-9203333709/10000000000) ≤ Real.cos (7257/2048) ∧ Real.cos (7257/2048) ≤ (-2300833427/2500000000)) ∧ ((-3911348701/10000000000) ≤ Real.sin (7257/2048) ∧ Real.sin (7257/2048) ≤ (-39113487/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp175 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 11 16 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 10 16 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt177 : ((-9998456653/10000000000) ≤ Real.cos (3199/1024) ∧ Real.cos (3199/1024) ≤ (-2499614163/2500000000)) ∧ ((87841561/5000000000) ≤ Real.sin (3199/1024) ∧ Real.sin (3199/1024) ≤ (175683123/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp178 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 11 16 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 10 16 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt180 : ((1806390691/10000000000) ≤ Real.cos (2845/2048) ∧ Real.cos (2845/2048) ≤ (451597673/2500000000)) ∧ ((9835494531/10000000000) ≤ Real.sin (2845/2048) ∧ Real.sin (2845/2048) ≤ (2458873633/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp181 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 11 16 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 10 16 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt183 : ((956460067/2500000000) ≤ Real.cos (10455/2048) ∧ Real.cos (10455/2048) ≤ (3825840269/10000000000)) ∧ ((-4619603507/5000000000) ≤ Real.sin (10455/2048) ∧ Real.sin (10455/2048) ≤ (-9239207013/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp184 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 11 16 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 10 16 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt186 : ((-76605377/200000000) ≤ Real.cos (2011/1024) ∧ Real.cos (2011/1024) ≤ (-3830268849/10000000000)) ∧ ((9237371949/10000000000) ≤ Real.sin (2011/1024) ∧ Real.sin (2011/1024) ≤ (184747439/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp187 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 11 16 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 10 16 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt189 : ((-268388823/10000000000) ≤ Real.cos (2399/512) ∧ Real.cos (2399/512) ≤ (-134194411/5000000000)) ∧ ((-2499099431/2500000000) ≤ Real.sin (2399/512) ∧ Real.sin (2399/512) ≤ (-9996397723/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp190 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 11 16 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 10 16 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt192 : ((3471956517/5000000000) ≤ Real.cos (1645/2048) ∧ Real.cos (1645/2048) ≤ (1388782607/2000000000)) ∧ ((7195976081/10000000000) ≤ Real.sin (1645/2048) ∧ Real.sin (1645/2048) ≤ (3597988041/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp193 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 11 16 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 10 16 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt195 : ((-4909160727/5000000000) ≤ Real.cos (6043/2048) ∧ Real.cos (6043/2048) ≤ (-9818321453/10000000000)) ∧ ((948757587/5000000000) ≤ Real.sin (6043/2048) ∧ Real.sin (6043/2048) ≤ (75900607/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp196 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 11 16 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 10 16 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt198 : ((1801763251/10000000000) ≤ Real.cos (5011/1024) ∧ Real.cos (5011/1024) ≤ (450440813/2500000000)) ∧ ((-2459085821/2500000000) ≤ Real.sin (5011/1024) ∧ Real.sin (5011/1024) ≤ (-9836343283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp199 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (11/16) 11 16 (1613363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 10 16 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt201 : ((2318131329/2500000000) ≤ Real.cos (393/1024) ∧ Real.cos (393/1024) ≤ (9272525317/10000000000)) ∧ ((1872182833/5000000000) ≤ Real.sin (393/1024) ∧ Real.sin (393/1024) ≤ (3744365667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp202 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (11/16) 11 16 (1519681/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 10 16 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt204 : ((-2151516163/5000000000) ≤ Real.cos (129/64) ∧ Real.cos (129/64) ≤ (-172121293/400000000)) ∧ ((9026844011/10000000000) ≤ Real.sin (129/64) ∧ Real.sin (129/64) ≤ (2256711003/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp205 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (11/16) 11 16 (1438313/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((13:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1688401/8388608) :=
  rpow_hi 13 (by norm_num) (5/8) 10 16 (1688401/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt207 : ((-927066251/1000000000) ≤ Real.cos (7221/2048) ∧ Real.cos (7221/2048) ≤ (-9270662509/10000000000)) ∧ ((-3748975413/10000000000) ≤ Real.sin (7221/2048) ∧ Real.sin (7221/2048) ≤ (-937243853/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp208 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (11/16) 11 16 (2733735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((14:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (805991/4194304) :=
  rpow_hi 14 (by norm_num) (5/8) 10 16 (805991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (1307/64) ≤ t) (h4 : t ≤ (2619/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1307/64) ≤ t ∧ t ≤ (2619/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (452971682495315649/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (907676232944412123/64000000000000000) := imul_nn (452971682495315649/32000000000000000) (907676232944412123/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (416545/262144) (423647/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1641/1024) (3551/262144) (by norm_num) hx2
  have hc2r : (-90553143/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-181953273/10000000000) := cos_encl2 _ (1641/1024) (isub (-90553143/2000000000) (-181953273/10000000000) (imul_py (-158687027/5000000000) (-158672467/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-135391661/10000000000) (135391661/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4994873131/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999261563/10000000000) := sin_encl2 _ (1641/1024) (iadd (4994873131/5000000000) (9999261563/10000000000) (imul_nn (312313919/312500000) (9994962417/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2149573/5000000000) (2149573/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-90553143/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-181953273/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4994873131/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9999261563/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-320153783/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-125903439/10000000000) := imul_px (-320153783/10000000000) (-125903439/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (864056599/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3535273663/5000000000) := imul_nn (864056599/1250000000) (3535273663/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (9679846217/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (9874096561/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (864056599/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3535273663/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (717943130644000823/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2877265584024108381/128000000000000000) := imul_nn (717943130644000823/32000000000000000) (2877265584024108381/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (939985/262144) (951343/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (1847/512) (5679/262144) (by norm_num) hx3
  have hc3r : (-2257949879/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8835092271/10000000000) := cos_encl2 _ (1847/512) (isub (-2257949879/2500000000) (-8835092271/10000000000) (imul_py (-4467247083/5000000000) (-8932397621/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-1946107/200000000) (1946107/200000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-73206127/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4297030339/10000000000) := sin_encl2 _ (1847/512) (iadd (-73206127/156250000) (-4297030339/10000000000) (imul_py (-561454779/1250000000) (-898116847/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-24194237/1250000000) (24194237/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2257949879/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8835092271/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-73206127/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4297030339/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1303628351/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4928790011/10000000000) := imul_px (-1303628351/2500000000) (-4928790011/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1352498863/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2397163443/10000000000) := imul_px (-1352498863/5000000000) (-2397163443/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4465332813/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (98906131/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2103727533/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4673383883/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (905943364991239053/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (181535246588766141/6400000000000000) := imul_nn (905943364991239053/32000000000000000) (181535246588766141/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (416545/131072) (423647/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (1641/512) (3551/131072) (by norm_num) hx4
  have hc4r : (-1249630333/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9959004337/10000000000) := cos_encl2 _ (1641/512) (isub (-1249630333/1250000000) (-9959004337/10000000000) (imul_py (-9979854743/10000000000) (-4988096129/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-17187921/10000000000) (17187921/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-226200593/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-363821493/10000000000) := sin_encl2 _ (1641/512) (iadd (-226200593/2500000000) (-363821493/10000000000) (imul_py (-634428347/10000000000) (-317097759/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-10814961/400000000) (10814961/400000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-1249630333/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9959004337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-226200593/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-363821493/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1249630631/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-596048263/1250000000) := imul_px (-1249630631/2500000000) (-596048263/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-226200647/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-340231/19531250) := imul_px (-226200647/5000000000) (-340231/19531250) hp4 hs4 (by norm_num)
  have hS4 : (-533189711/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (88460223/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (938763443/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4499185611/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (2103535351550149269/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (421511789266723881/12800000000000000) := imul_nn (2103535351550149269/64000000000000000) (421511789266723881/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (380583/262144) (397145/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (1519/1024) (8281/262144) (by norm_num) hx5
  have hc5r : (111548357/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (118755607/1000000000) := cos_encl2 _ (1519/1024) (isub (111548357/2000000000) (118755607/1000000000) (imul_nn (872431169/10000000000) (436433343/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-39336173/1250000000) (39336173/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (2482322119/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9989405779/10000000000) := sin_encl2 _ (1519/1024) (iadd (2482322119/2500000000) (9989405779/10000000000) (imul_nn (4978430953/5000000000) (9961832349/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-2757343/1000000000) (2757343/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (111548357/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (118755607/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (2482322119/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9989405779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (3706169/156250000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (265545713/5000000000) := imul_nn (3706169/156250000) (265545713/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2111349573/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4467399809/10000000000) := imul_nn (2111349573/5000000000) (4467399809/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-59198979/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (22125371/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3988876459/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (448329271/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (2341829626279847147/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (938523609982121391/25600000000000000) := imul_nn (2341829626279847147/64000000000000000) (938523609982121391/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (1356533/262144) (1374987/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5335/1024) (9227/262144) (by norm_num) hx6
  have hc6r : (2230337189/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5082235383/10000000000) := cos_encl2 _ (5335/1024) (isub (2230337189/5000000000) (5082235383/10000000000) (imul_nn (2384988283/5000000000) (954586639/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-77325547/2500000000) (77325547/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-895543911/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8613998241/10000000000) := sin_encl2 _ (5335/1024) (iadd (-895543911/1000000000) (-8613998241/10000000000) (imul_py (-8787440397/10000000000) (-4390998477/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-167998713/10000000000) (167998713/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2230337189/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (5082235383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-895543911/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8613998241/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1721898377/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2074814589/10000000000) := imul_nn (1721898377/10000000000) (2074814589/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-914010977/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-3325154077/10000000000) := imul_px (-914010977/2500000000) (-3325154077/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (712951741/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2782826461/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (432170901/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5641431343/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (2543304564814073353/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1274084670094549569/32000000000000000) := imul_nn (2543304564814073353/64000000000000000) (1274084670094549569/32000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2139113/1048576) (2219031/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (133/64) (39959/1048576) (by norm_num) hx7
  have hc7r : (-648940169/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90436667/200000000) := cos_encl2 _ (133/64) (isub (-648940169/1250000000) (-90436667/200000000) (imul_py (-4858441221/10000000000) (-4854913481/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-333080131/10000000000) (333080131/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4274481693/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8925599589/10000000000) := sin_encl2 _ (133/64) (iadd (4274481693/5000000000) (8925599589/10000000000) (imul_nn (8734108243/10000000000) (2185113683/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-185144857/10000000000) (185144857/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-648940169/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-90436667/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4274481693/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8925599589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-981105687/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1608259063/10000000000) := imul_px (-981105687/5000000000) (-1608259063/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3040569341/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (168678041/500000000) := imul_nn (3040569341/10000000000) (168678041/500000000) hp7 hs7 (by norm_num)
  have hS7 : (-134076973/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (587283699/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (7362278351/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (9014992163/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (2717830094974323607/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5446057397661824013/128000000000000000) := imul_nn (2717830094974323607/64000000000000000) (5446057397661824013/128000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (1249635/262144) (1270941/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (4923/1024) (10653/262144) (by norm_num) hx8
  have hc8r : (272759913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (677690963/5000000000) := cos_encl2 _ (4923/1024) (isub (272759913/5000000000) (677690963/5000000000) (imul_nn (950058309/10000000000) (950843443/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-404538483/10000000000) (404538483/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4996666273/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9907832037/10000000000) := sin_encl2 _ (4923/1024) (iadd (-4996666273/5000000000) (-9907832037/10000000000) (imul_py (-4977346099/5000000000) (-1989294477/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-9660087/2500000000) (9660087/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (272759913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (677690963/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4996666273/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9907832037/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (180735639/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (47920007/1000000000) := imul_nn (180735639/10000000000) (47920007/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1766589017/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-3282554127/10000000000) := imul_px (-1766589017/5000000000) (-3282554127/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-355572253/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (413441867/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3829100317/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1433109509/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (717943130644304047/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (5754531168045893709/128000000000000000) := imul_nn (717943130644304047/16000000000000000) (5754531168045893709/128000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (466167/524288) (511241/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1909/2048) (22537/524288) (by norm_num) hx9
  have hc9r : (1122124597/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3153195271/5000000000) := cos_encl2 _ (1909/2048) (isub (1122124597/2000000000) (3153195271/5000000000) (imul_nn (238230119/400000000) (745157569/1250000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-34512999/1000000000) (34512999/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (3882620223/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4142579403/5000000000) := sin_encl2 _ (1909/2048) (iadd (3882620223/5000000000) (4142579403/5000000000) (imul_nn (8021490693/10000000000) (8028908559/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-256250247/10000000000) (256250247/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1122124597/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3153195271/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (3882620223/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4142579403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1746101579/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (131383199/625000000) := imul_nn (1746101579/10000000000) (131383199/625000000) hp9 hc9 (by norm_num)
  have hi9 : (483329521/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2761720919/10000000000) := imul_nn (483329521/2000000000) (2761720919/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (695264663/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (938974663/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3122873961/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1698831791/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (300947871654199477/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3015235179276871311/64000000000000000) := imul_nn (300947871654199477/6400000000000000) (3015235179276871311/64000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (99641/32768) (102599/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (395/128) (1479/32768) (by norm_num) hx10
  have hc10r : (-5004811891/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2487309739/2500000000) := cos_encl2 _ (395/128) (isub (-5004811891/5000000000) (-2487309739/2500000000) (imul_py (-9984516517/10000000000) (-9974346221/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-5021453/2000000000) (5021453/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1313019/125000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (251730097/2500000000) := sin_encl2 _ (395/128) (iadd (1313019/125000000) (251730097/2500000000) (imul_nn (277848823/5000000000) (278132131/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-225328063/5000000000) (225328063/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-5004811891/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2487309739/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1313019/125000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (251730097/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1582661219/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1463893919/5000000000) := imul_px (-1582661219/5000000000) (-1463893919/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (6182167/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (318416333/10000000000) := imul_nn (6182167/2000000000) (318416333/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-221849139/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (414055407/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6276658757/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1101571911/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (1567024560773123119/32000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6280087719461269797/128000000000000000) := imul_nn (1567024560773123119/32000000000000000) (6280087719461269797/128000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (2614737/524288) (2663983/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (5155/1024) (24623/524288) (by norm_num) hx11
  have hc11r : (2713630891/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (902049591/2500000000) := cos_encl2 _ (5155/1024) (isub (2713630891/10000000000) (902049591/2500000000) (imul_nn (126366827/400000000) (158132929/500000000) pt27.1 hd11.1 (by norm_num)) (imul_nx (-55692473/1250000000) (55692473/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-4817619569/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-186554211/200000000) := sin_encl2 _ (5155/1024) (iadd (-4817619569/5000000000) (-186554211/200000000) (imul_py (-9486705999/10000000000) (-9476243689/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-148533139/10000000000) (148533139/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (2713630891/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (902049591/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-4817619569/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-186554211/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (759120421/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (1087913181/10000000000) := imul_nn (759120421/10000000000) (1087913181/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-2905135083/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-2609365771/10000000000) := imul_px (-2905135083/10000000000) (-2609365771/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-1015672691/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (383204799/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1685761837/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6203209517/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (3247772991271691341/64000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (6507970515797110767/128000000000000000) := imul_nn (3247772991271691341/64000000000000000) (6507970515797110767/128000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (503889/1048576) (606127/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (271/512) (51119/1048576) (by norm_num) hx12
  have hc12r : (8375209811/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (887777923/1000000000) := cos_encl2 _ (271/512) (isub (8375209811/10000000000) (887777923/1000000000) (imul_nn (8621365937/10000000000) (134869111/156250000) pt30.1 hd12.1 (by norm_num)) (imul_px (-123078063/5000000000) (123078063/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (2311233093/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (5470064751/10000000000) := sin_encl2 _ (271/512) (iadd (2311233093/5000000000) (5470064751/10000000000) (imul_nn (2521632693/5000000000) (5049265551/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_px (-525999/12500000) (525999/12500000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (8375209811/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (887777923/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (2311233093/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5470064751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (1118537127/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (320349457/1250000000) := imul_nn (1118537127/5000000000) (320349457/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (308672867/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1579072629/10000000000) := imul_nn (308672867/2500000000) (1579072629/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1221401563/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4478819651/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2303107571/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3891141073/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (3352388810201002893/64000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (671760236719410417/12800000000000000) := imul_nn (3352388810201002893/64000000000000000) (671760236719410417/12800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (277251/131072) (290429/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4435/2048) (6589/131072) (by norm_num) hx13
  have hc13r : (-3009623229/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1294848407/2500000000) := cos_encl2 _ (4435/2048) (isub (-3009623229/5000000000) (-1294848407/2500000000) (imul_py (-1400714941/2500000000) (-2797890161/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-208193347/5000000000) (208193347/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (7990870253/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (342585943/400000000) := sin_encl2 _ (4435/2048) (iadd (7990870253/10000000000) (342585943/400000000) (imul_nn (1654505293/2000000000) (8282992363/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-70414053/2500000000) (70414053/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3009623229/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1294848407/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (7990870253/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (342585943/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-417359873/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1325855833/10000000000) := imul_px (-417359873/2500000000) (-1325855833/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (204555643/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (2375407397/10000000000) := imul_nn (204555643/1000000000) (2375407397/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-448037929/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1576481909/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1662942893/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (10157689543/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (43115599122573953/800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (863961393283087761/16000000000000000) := imul_nn (43115599122573953/800000000000000) (863961393283087761/16000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 8 (3805293/1048576) (3913619/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (3769/1024) (54163/1048576) (by norm_num) hx14
  have hc14r : (-2211754229/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4152624519/5000000000) := cos_encl2 _ (3769/1024) (isub (-2211754229/2500000000) (-4152624519/5000000000) (imul_py (-8581857337/10000000000) (-8570408617/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-265159579/10000000000) (265159579/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-557667917/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-117081469/250000000) := sin_encl2 _ (3769/1024) (iadd (-557667917/1000000000) (-117081469/250000000) (imul_py (-1026678619/2000000000) (-1025308967/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-17731443/400000000) (17731443/400000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-2211754229/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4152624519/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-557667917/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-117081469/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-2364466003/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2043957501/10000000000) := imul_px (-2364466003/10000000000) (-2043957501/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-372607751/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-576285059/5000000000) := imul_px (-372607751/2500000000) (-576285059/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-703125983/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1109006317/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (645167571/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (360204777/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (3539421612839361197/64000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (27704622955816521/500000000000000) := imul_nn (3539421612839361197/64000000000000000) (27704622955816521/500000000000000) hT hL15 (by norm_num)
  have hx15 := ared 8 (2641293/524288) (2696819/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (5213/1024) (27763/524288) (by norm_num) hx15
  have hc15r : (79934561/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1046675613/2500000000) := cos_encl2 _ (5213/1024) (isub (79934561/250000000) (1046675613/2500000000) (imul_nn (3689452419/10000000000) (3694632473/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-492069979/10000000000) (492069979/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2372024493/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1816756087/2000000000) := sin_encl2 _ (5213/1024) (iadd (-2372024493/2500000000) (-1816756087/2000000000) (imul_py (-4646226719/5000000000) (-9279424969/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-97822267/5000000000) (97822267/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (79934561/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1046675613/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2372024493/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1816756087/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (758570313/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (540501269/5000000000) := imul_nn (758570313/10000000000) (540501269/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-2449817751/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-86204091/400000000) := imul_px (-2449817751/10000000000) (-86204091/400000000) hp15 hs15 (by norm_num)
  have hS15 : (-2053933619/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (438001771/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (2711522817/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (137000343/200000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (-273751107/2500000000) (102696681/1000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (13843595007/2500000000) (140157772781/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (2275710939/2000000000) (1621503807/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (13131586059/2000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (157399777661/10000000000) := iadd (13131586059/2000000000) (157399777661/10000000000) (iadd (135698439/25000000) (141184739591/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2626587963/625000000) (44809634307/10000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-137000343/400000000) (-15887829/125000000) hM hI15 (by norm_num)
  have f3 := icmul (-7349453253/2000000000) (-258612273/80000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (-8427846963/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (84981909147/10000000000) := isub (-8427846963/10000000000) (84981909147/10000000000) (isub (-1273574409/312500000) (24117321441/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-540501269/10000000000) (-177789917/5000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-5012556789/1000000000) (-5501403659/1250000000) hT hi15 (by norm_num)
  have hY := iadd (-50666069159/10000000000) (-22183404553/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1549142811/1000000000) (2764790671/1250000000) hT hr15 (by norm_num)
  have v2 := imul_nx (1010204191/10000000000) (306227219/2500000000) hM hi15 (by norm_num)
  have hYI := isub (7133259617/5000000000) (21108121177/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-418915588379/1000000000) (-1043218383789/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (6394042969/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-226424407123/5000000000) (-316541798367/10000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-1566423997/5000000000) (0) hwi hi15 (by norm_num)
  have hZ := iadd (-2849885389/62500000) (-316541798367/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (172799417/1250000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (89929692489/1000000000) (513133422291/5000000000) hw hi15 (by norm_num)
  have hZI := isub (-513133422291/5000000000) (-448957264777/5000000000) g3 g4 (by norm_num)
  have hPR2 : (85308103391/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (36194849339/2000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-12341695011/5000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (72860235477/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (85308103391/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 15 σ t (1/2) (17/32) (2619/128) (4331861/16777216) (85308103391/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1307/64) ≤ t) (h4 : t ≤ (2619/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1307/64) ≤ t ∧ t ≤ (2619/128) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp42 rp43 h1 h2
  have hx2r : (452971682495315649/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (907676232944412123/64000000000000000) := imul_nn (452971682495315649/32000000000000000) (907676232944412123/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (416545/262144) (423647/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1641/1024) (3551/262144) (by norm_num) hx2
  have hc2r : (-90553143/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-181953273/10000000000) := cos_encl2 _ (1641/1024) (isub (-90553143/2000000000) (-181953273/10000000000) (imul_py (-158687027/5000000000) (-158672467/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-135391661/10000000000) (135391661/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4994873131/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999261563/10000000000) := sin_encl2 _ (1641/1024) (iadd (4994873131/5000000000) (9999261563/10000000000) (imul_nn (312313919/312500000) (9994962417/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2149573/5000000000) (2149573/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-90553143/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-181953273/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4994873131/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9999261563/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-313293541/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-123205583/10000000000) := imul_px (-313293541/10000000000) (-123205583/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1691083227/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (6919039931/10000000000) := imul_nn (1691083227/2500000000) (6919039931/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (9686706459/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (9876794417/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1691083227/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (6919039931/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp44 rp45 h1 h2
  have hx3r : (717943130644000823/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2877265584024108381/128000000000000000) := imul_nn (717943130644000823/32000000000000000) (2877265584024108381/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (939985/262144) (951343/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (1847/512) (5679/262144) (by norm_num) hx3
  have hc3r : (-2257949879/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8835092271/10000000000) := cos_encl2 _ (1847/512) (isub (-2257949879/2500000000) (-8835092271/10000000000) (imul_py (-4467247083/5000000000) (-8932397621/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-1946107/200000000) (1946107/200000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-73206127/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4297030339/10000000000) := sin_encl2 _ (1847/512) (iadd (-73206127/156250000) (-4297030339/10000000000) (imul_py (-561454779/1250000000) (-898116847/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-24194237/1250000000) (24194237/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2257949879/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8835092271/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-73206127/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4297030339/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5038528819/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4762448383/10000000000) := imul_px (-5038528819/10000000000) (-4762448383/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-653426693/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1158130813/5000000000) := imul_px (-653426693/2500000000) (-1158130813/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (116204441/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2557173017/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (518828267/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (920555661/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (905943364991239053/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (181535246588766141/6400000000000000) := imul_nn (905943364991239053/32000000000000000) (181535246588766141/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (416545/131072) (423647/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (1641/512) (3551/131072) (by norm_num) hx4
  have hc4r : (-1249630333/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9959004337/10000000000) := cos_encl2 _ (1641/512) (isub (-1249630333/1250000000) (-9959004337/10000000000) (imul_py (-9979854743/10000000000) (-4988096129/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-17187921/10000000000) (17187921/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-226200593/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-363821493/10000000000) := sin_encl2 _ (1641/512) (iadd (-226200593/2500000000) (-363821493/10000000000) (imul_py (-634428347/10000000000) (-317097759/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-10814961/400000000) (10814961/400000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-1249630333/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9959004337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-226200593/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-363821493/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1196650473/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-913244433/2000000000) := imul_px (-1196650473/2500000000) (-913244433/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-433220993/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-41703209/2500000000) := imul_px (-433220993/10000000000) (-41703209/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (-34606063/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (548123869/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3717405143/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4435965469/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp48 rp49 h1 h2
  have hx5r : (2103535351550149269/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (421511789266723881/12800000000000000) := imul_nn (2103535351550149269/64000000000000000) (421511789266723881/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (380583/262144) (397145/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (1519/1024) (8281/262144) (by norm_num) hx5
  have hc5r : (111548357/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (118755607/1000000000) := cos_encl2 _ (1519/1024) (isub (111548357/2000000000) (118755607/1000000000) (imul_nn (872431169/10000000000) (436433343/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-39336173/1250000000) (39336173/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (2482322119/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9989405779/10000000000) := sin_encl2 _ (1519/1024) (iadd (2482322119/2500000000) (9989405779/10000000000) (imul_nn (4978430953/5000000000) (9961832349/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-2757343/1000000000) (2757343/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (111548357/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (118755607/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (2482322119/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9989405779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (225560147/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (126260193/2500000000) := imul_nn (225560147/10000000000) (126260193/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4015571067/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4248268637/10000000000) := imul_nn (4015571067/10000000000) (4248268637/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (17427179/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1053164641/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (773297621/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4342117053/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp50 rp51 h1 h2
  have hx6r : (2341829626279847147/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (938523609982121391/25600000000000000) := imul_nn (2341829626279847147/64000000000000000) (938523609982121391/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (1356533/262144) (1374987/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5335/1024) (9227/262144) (by norm_num) hx6
  have hc6r : (2230337189/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5082235383/10000000000) := cos_encl2 _ (5335/1024) (isub (2230337189/5000000000) (5082235383/10000000000) (imul_nn (2384988283/5000000000) (954586639/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-77325547/2500000000) (77325547/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-895543911/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8613998241/10000000000) := sin_encl2 _ (5335/1024) (iadd (-895543911/1000000000) (-8613998241/10000000000) (imul_py (-8787440397/10000000000) (-4390998477/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-167998713/10000000000) (167998713/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2230337189/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (5082235383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-895543911/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8613998241/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1628134491/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1961833319/10000000000) := imul_nn (1628134491/10000000000) (1961833319/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1728479449/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-3144086849/10000000000) := imul_px (-1728479449/5000000000) (-3144086849/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (857635193/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (75374949/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (133625541/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5540147257/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7r : (2543304564814073353/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1274084670094549569/32000000000000000) := imul_nn (2543304564814073353/64000000000000000) (1274084670094549569/32000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2139113/1048576) (2219031/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (133/64) (39959/1048576) (by norm_num) hx7
  have hc7r : (-648940169/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90436667/200000000) := cos_encl2 _ (133/64) (isub (-648940169/1250000000) (-90436667/200000000) (imul_py (-4858441221/10000000000) (-4854913481/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-333080131/10000000000) (333080131/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4274481693/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8925599589/10000000000) := sin_encl2 _ (133/64) (iadd (4274481693/5000000000) (8925599589/10000000000) (imul_nn (8734108243/10000000000) (2185113683/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-185144857/10000000000) (185144857/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-648940169/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-90436667/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4274481693/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8925599589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1846445373/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-756687817/5000000000) := imul_px (-1846445373/10000000000) (-756687817/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (8941197/31250000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3174528417/10000000000) := imul_nn (8941197/31250000) (3174528417/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (-131174987/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (750811163/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (223037511/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4357337837/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp54 rp55 h1 h2
  have hx8r : (2717830094974323607/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5446057397661824013/128000000000000000) := imul_nn (2717830094974323607/64000000000000000) (5446057397661824013/128000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (1249635/262144) (1270941/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (4923/1024) (10653/262144) (by norm_num) hx8
  have hc8r : (272759913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (677690963/5000000000) := cos_encl2 _ (4923/1024) (isub (272759913/5000000000) (677690963/5000000000) (imul_nn (950058309/10000000000) (950843443/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-404538483/10000000000) (404538483/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4996666273/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9907832037/10000000000) := sin_encl2 _ (4923/1024) (iadd (-4996666273/5000000000) (-9907832037/10000000000) (imul_py (-4977346099/5000000000) (-1989294477/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-9660087/2500000000) (9660087/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (272759913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (677690963/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4996666273/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9907832037/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (169364443/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (449050663/10000000000) := imul_nn (169364443/10000000000) (449050663/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-827721049/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-3076028361/10000000000) := imul_px (-827721049/2500000000) (-3076028361/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2386841/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1950672989/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (956579039/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5638647313/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp56 rp57 h1 h2
  have hx9r : (717943130644304047/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (5754531168045893709/128000000000000000) := imul_nn (717943130644304047/16000000000000000) (5754531168045893709/128000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (466167/524288) (511241/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1909/2048) (22537/524288) (by norm_num) hx9
  have hc9r : (1122124597/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3153195271/5000000000) := cos_encl2 _ (1909/2048) (isub (1122124597/2000000000) (3153195271/5000000000) (imul_nn (238230119/400000000) (745157569/1250000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-34512999/1000000000) (34512999/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (3882620223/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4142579403/5000000000) := sin_encl2 _ (1909/2048) (iadd (3882620223/5000000000) (4142579403/5000000000) (imul_nn (8021490693/10000000000) (8028908559/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-256250247/10000000000) (256250247/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1122124597/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3153195271/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (3882620223/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4142579403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (815116009/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1962635711/10000000000) := imul_nn (815116009/5000000000) (1962635711/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1128140639/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (515691137/2000000000) := imul_nn (1128140639/5000000000) (515691137/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (834210737/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (39133087/100000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3041298717/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (4108551499/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp58 rp59 h1 h2
  have hx10r : (300947871654199477/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3015235179276871311/64000000000000000) := imul_nn (300947871654199477/6400000000000000) (3015235179276871311/64000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (99641/32768) (102599/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (395/128) (1479/32768) (by norm_num) hx10
  have hc10r : (-5004811891/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2487309739/2500000000) := cos_encl2 _ (395/128) (isub (-5004811891/5000000000) (-2487309739/2500000000) (imul_py (-9984516517/10000000000) (-9974346221/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-5021453/2000000000) (5021453/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1313019/125000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (251730097/2500000000) := sin_encl2 _ (395/128) (iadd (1313019/125000000) (251730097/2500000000) (imul_nn (277848823/5000000000) (278132131/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-225328063/5000000000) (225328063/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-5004811891/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2487309739/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1313019/125000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (251730097/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1472780209/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2724517487/10000000000) := imul_px (-1472780209/5000000000) (-2724517487/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (14382379/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (296309323/10000000000) := imul_nn (14382379/5000000000) (296309323/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-1247206/9765625) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1188791213/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (381960137/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8513412321/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp60 rp61 h1 h2
  have hx11r : (1567024560773123119/32000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6280087719461269797/128000000000000000) := imul_nn (1567024560773123119/32000000000000000) (6280087719461269797/128000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (2614737/524288) (2663983/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (5155/1024) (24623/524288) (by norm_num) hx11
  have hc11r : (2713630891/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (902049591/2500000000) := cos_encl2 _ (5155/1024) (isub (2713630891/10000000000) (902049591/2500000000) (imul_nn (126366827/400000000) (158132929/500000000) pt27.1 hd11.1 (by norm_num)) (imul_nx (-55692473/1250000000) (55692473/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-4817619569/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-186554211/200000000) := sin_encl2 _ (5155/1024) (iadd (-4817619569/5000000000) (-186554211/200000000) (imul_py (-9486705999/10000000000) (-9476243689/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-148533139/10000000000) (148533139/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (2713630891/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (902049591/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-4817619569/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-186554211/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (70431539/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (1009370873/10000000000) := imul_nn (70431539/1000000000) (1009370873/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-1347698873/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-605245367/2500000000) := imul_px (-1347698873/5000000000) (-605245367/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (-286411777/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1099081043/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1707982223/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6092430853/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp62 rp63 h1 h2
  have hx12r : (3247772991271691341/64000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (6507970515797110767/128000000000000000) := imul_nn (3247772991271691341/64000000000000000) (6507970515797110767/128000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (503889/1048576) (606127/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (271/512) (51119/1048576) (by norm_num) hx12
  have hc12r : (8375209811/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (887777923/1000000000) := cos_encl2 _ (271/512) (isub (8375209811/10000000000) (887777923/1000000000) (imul_nn (8621365937/10000000000) (134869111/156250000) pt30.1 hd12.1 (by norm_num)) (imul_px (-123078063/5000000000) (123078063/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (2311233093/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (5470064751/10000000000) := sin_encl2 _ (271/512) (iadd (2311233093/5000000000) (5470064751/10000000000) (imul_nn (2521632693/5000000000) (5049265551/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_px (-525999/12500000) (525999/12500000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (8375209811/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (887777923/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (2311233093/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5470064751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (2069931639/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (296414567/1250000000) := imul_nn (2069931639/10000000000) (296414567/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (1142441709/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (730546157/5000000000) := imul_nn (1142441709/10000000000) (730546157/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (299421617/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2284739311/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (911681231/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7553523167/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp64 rp65 h1 h2
  have hx13r : (3352388810201002893/64000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (671760236719410417/12800000000000000) := imul_nn (3352388810201002893/64000000000000000) (671760236719410417/12800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (277251/131072) (290429/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4435/2048) (6589/131072) (by norm_num) hx13
  have hc13r : (-3009623229/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1294848407/2500000000) := cos_encl2 _ (4435/2048) (isub (-3009623229/5000000000) (-1294848407/2500000000) (imul_py (-1400714941/2500000000) (-2797890161/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-208193347/5000000000) (208193347/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (7990870253/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (342585943/400000000) := sin_encl2 _ (4435/2048) (iadd (7990870253/10000000000) (342585943/400000000) (imul_nn (1654505293/2000000000) (8282992363/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-70414053/2500000000) (70414053/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3009623229/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1294848407/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (7990870253/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (342585943/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-61633951/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1223729829/10000000000) := imul_px (-61633951/400000000) (-1223729829/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (75519777/400000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (2192438597/10000000000) := imul_nn (75519777/400000000) (2192438597/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-4374069/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (3345748793/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (322320029/500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2436490441/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp66 rp67 h1 h2
  have hx14r : (43115599122573953/800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (863961393283087761/16000000000000000) := imul_nn (43115599122573953/800000000000000) (863961393283087761/16000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 8 (3805293/1048576) (3913619/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (3769/1024) (54163/1048576) (by norm_num) hx14
  have hc14r : (-2211754229/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4152624519/5000000000) := cos_encl2 _ (3769/1024) (isub (-2211754229/2500000000) (-4152624519/5000000000) (imul_py (-8581857337/10000000000) (-8570408617/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-265159579/10000000000) (265159579/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-557667917/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-117081469/250000000) := sin_encl2 _ (3769/1024) (iadd (-557667917/1000000000) (-117081469/250000000) (imul_py (-1026678619/2000000000) (-1025308967/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-17731443/400000000) (17731443/400000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-2211754229/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4152624519/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-557667917/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-117081469/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-2177291543/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-470538749/2500000000) := imul_px (-2177291543/10000000000) (-470538749/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-686223193/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1061331073/10000000000) := imul_px (-686223193/5000000000) (-1061331073/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2221032233/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1463593797/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (2536977097/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8684630691/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-686059593/10000000000) (52055443/500000000) hM hS14 (by norm_num)
  have e2 := imul_nn (20723931661/2000000000) (8884784289/500000000) hT hI14 (by norm_num)
  have e3 := icmul (-15241040801/5000000000) (-3293771243/1250000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (7245151711/1000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (19048328087/1250000000) := iadd (7245151711/1000000000) (19048328087/1250000000) (iadd (12866699839/1250000000) (2234209933/125000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9088880341/2000000000) (14973250603/5000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-4070920637/10000000000) (-2219854959/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-4803562351/2500000000) (-7429317511/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (-7091477931/2500000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (53231671247/10000000000) := isub (-7091477931/2500000000) (53231671247/10000000000) (isub (-21612273373/5000000000) (34017421843/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (82344281/1000000000) (1020605411/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-28081539727/10000000000) (-10837185253/5000000000) hT hi14 (by norm_num)
  have hY := iadd (-27258096917/10000000000) (-4130753019/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-44549426181/10000000000) (-19218567029/5000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (58041543/1250000000) (160833561/2500000000) hM hi14 (by norm_num)
  have hYI := isub (-1807710417/400000000) (-19450733201/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-209456817627/500000000) (-2086427001953/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1307/1024) (2619/1024) hT h2s (by norm_num)
  have g1 := imul_nx (785395801103/10000000000) (456048557643/5000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-1755096233/5000000000) (-338662039/2500000000) hwi hi14 (by norm_num)
  have hZ := iadd (781885608637/10000000000) (91074246713/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5568678273/10000000000) (-1201160439/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (442877961743/10000000000) (574936504751/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-36281573939/625000000) (-445280282621/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4371624033/500000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (171436759269/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-6185283259/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (18294393397/2500000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4371624033/500000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 14 σ t (17/32) (9/16) (2619/128) (2064475/8388608) (4371624033/500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (2619/128) ≤ t) (h4 : t ≤ (41/2)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2619/128) ≤ t ∧ t ≤ (41/2) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (907676232942028833/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (14209517201497097/1000000000000000) := imul_nn (907676232942028833/64000000000000000) (14209517201497097/1000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1694121/1048576) (1722967/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3337/2048) (14423/1048576) (by norm_num) hx2
  have hc2r : (-722959111/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-448278987/10000000000) := cos_encl2 _ (3337/2048) (isub (-722959111/10000000000) (-448278987/10000000000) (imul_py (-2342587/40000000) (-146397837/2500000000) pt68.1 hd2.1 (by norm_num)) (imul_px (-137312361/10000000000) (137312361/10000000000) pt68.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9973836327/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4995445823/5000000000) := sin_encl2 _ (3337/2048) (iadd (9973836327/10000000000) (4995445823/5000000000) (imul_nn (311934119/312500000) (1996567233/2000000000) pt68.2 hd2.1 (by norm_num)) (imul_nx (-8055481/10000000000) (8055481/10000000000) pt68.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-722959111/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-448278987/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9973836327/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4995445823/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-511209411/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-310188793/10000000000) := imul_px (-511209411/10000000000) (-310188793/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1725360959/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (7064628899/10000000000) := imul_nn (1725360959/2500000000) (7064628899/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (9488790589/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (9689811207/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1725360959/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (7064628899/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1438632792009669591/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (45043103835428959/2000000000000000) := imul_nn (1438632792009669591/64000000000000000) (45043103835428959/2000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3805053/1048576) (3850371/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1869/512) (22659/1048576) (by norm_num) hx3
  have hc3r : (-8838571747/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1078250349/1250000000) := cos_encl2 _ (1869/512) (isub (-8838571747/10000000000) (-1078250349/1250000000) (imul_py (-8733306801/10000000000) (-4365633869/5000000000) pt69.1 hd3.1 (by norm_num)) (imul_nx (-52632473/5000000000) (52632473/5000000000) pt69.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-5059999009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1170355063/2500000000) := sin_encl2 _ (1869/512) (iadd (-5059999009/10000000000) (-1170355063/2500000000) (imul_py (-4871278307/10000000000) (-2435070477/5000000000) pt69.2 hd3.1 (by norm_num)) (imul_nx (-94360351/5000000000) (94360351/5000000000) pt69.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8838571747/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1078250349/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-5059999009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1170355063/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5102953267/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4812146279/10000000000) := imul_px (-5102953267/10000000000) (-4812146279/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2921392643/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2611601177/10000000000) := imul_px (-2921392643/10000000000) (-2611601177/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2192918661/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (152427029/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3980051193/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2226513861/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1815352465885275501/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (2841903440297599/100000000000000) := imul_nn (1815352465885275501/64000000000000000) (2841903440297599/100000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1694571/524288) (1723029/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (6675/2048) (14229/524288) (by norm_num) hx4
  have hc4r : (-9962697011/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2473827141/2500000000) := cos_encl2 _ (6675/2048) (isub (-9962697011/10000000000) (-2473827141/2500000000) (imul_py (-1986166291/2000000000) (-248179353/250000000) pt70.1 hd4.1 (by norm_num)) (imul_nx (-7966389/2500000000) (7966389/2500000000) pt70.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-288730343/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-904180451/10000000000) := sin_encl2 _ (6675/2048) (iadd (-288730343/2000000000) (-904180451/10000000000) (imul_py (-1174132289/10000000000) (-1173699877/10000000000) pt70.2 hd4.1 (by norm_num)) (imul_nx (-134759713/5000000000) (134759713/5000000000) pt70.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-9962697011/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2473827141/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-288730343/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-904180451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-2490674847/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-4737888473/10000000000) := imul_px (-2490674847/5000000000) (-4737888473/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-72182603/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-216461473/5000000000) := imul_px (-72182603/1000000000) (-216461473/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (-148878093/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (27955291/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3258225163/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (502513097/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (4215117892662464373/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (6598695440983459/200000000000000) := imul_nn (4215117892662464373/128000000000000000) (6598695440983459/200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1587795/1048576) (1654189/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1583/1024) (33197/1048576) (by norm_num) hx5
  have hc5r : (-33832367/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (56544631/1000000000) := cos_encl2 _ (1583/1024) (isub (-33832367/5000000000) (56544631/1000000000) (imul_nn (124414203/5000000000) (24895317/1000000000) pt71.1 hd5.1 (by norm_num)) (imul_px (-15824657/500000000) (15824657/500000000) pt71.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (4992004523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2501195569/2500000000) := sin_encl2 _ (1583/1024) (iadd (4992004523/5000000000) (2501195569/2500000000) (imul_nn (4995945343/5000000000) (2499225159/2500000000) pt71.2 hd5.1 (by norm_num)) (imul_px (-197041/250000000) (197041/250000000) pt71.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-33832367/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (56544631/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (4992004523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2501195569/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-30260601/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (15804711/625000000) := imul_px (-30260601/10000000000) (15804711/625000000) hp5 hc5 (by norm_num)
  have hi5 : (530746319/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (447427639/1000000000) := imul_nn (530746319/1250000000) (447427639/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-625772973/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (392651831/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1500839143/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4247190583/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (4692618049905829899/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (14692427647677349/400000000000000) := imul_nn (4692618049905829899/128000000000000000) (14692427647677349/400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (171873/32768) (174175/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (5407/1024) (1151/32768) (by norm_num) hx6
  have hc6r : (5079055383/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (354663867/625000000) := cos_encl2 _ (5407/1024) (isub (5079055383/10000000000) (354663867/625000000) (imul_nn (2687589803/5000000000) (5378497649/10000000000) pt72.1 hd6.1 (by norm_num)) (imul_nx (-296124223/10000000000) (296124223/10000000000) pt72.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8619330721/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8236282589/10000000000) := sin_encl2 _ (5407/1024) (iadd (-8619330721/10000000000) (-8236282589/10000000000) (imul_py (-8430407051/10000000000) (-8425206259/10000000000) pt72.2 hd6.1 (by norm_num)) (imul_px (-18892367/1000000000) (18892367/1000000000) pt72.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (5079055383/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (354663867/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8619330721/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8236282589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (490151067/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (28958193/125000000) := imul_nn (490151067/2500000000) (28958193/125000000) hp6 hc6 (by norm_num)
  have hi6 : (-879707047/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-127173969/400000000) := imul_px (-879707047/2500000000) (-127173969/400000000) hp6 hs6 (by norm_num)
  have hS6 : (266966259/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2709307271/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3985367527/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5315031941/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (5096338680373418601/128000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (19945579027826091/500000000000000) := imul_nn (5096338680373418601/128000000000000000) (19945579027826091/500000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (277291/131072) (287317/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4411/2048) (5013/131072) (by norm_num) hx7
  have hc7r : (-5824692939/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5182102399/10000000000) := cos_encl2 _ (4411/2048) (isub (-5824692939/10000000000) (-5182102399/10000000000) (imul_py (-1101082191/2000000000) (-5501384383/10000000000) pt73.1 hd7.1 (by norm_num)) (imul_px (-4988781/156250000) (4988781/156250000) pt73.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (325256567/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8558641431/10000000000) := sin_encl2 _ (4411/2048) (iadd (325256567/400000000) (8558641431/10000000000) (imul_nn (333678999/400000000) (8348080631/10000000000) pt73.2 hd7.1 (by norm_num)) (imul_nx (-263201/12500000) (263201/12500000) pt73.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5824692939/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5182102399/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (325256567/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8558641431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-2201527829/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-184309383/1000000000) := imul_px (-2201527829/10000000000) (-184309383/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (2892061589/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3234863621/10000000000) := imul_nn (2892061589/10000000000) (3234863621/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (-433348267/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (866213441/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1719357279/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4274947781/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (5446057397657041719/128000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (85257103208909807/2000000000000000) := imul_nn (5446057397657041719/128000000000000000) (85257103208909807/2000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (5083387/1048576) (5168901/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2503/512) (42757/1048576) (by norm_num) hx8
  have hc8r : (1350811817/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1077578059/5000000000) := cos_encl2 _ (2503/512) (isub (1350811817/10000000000) (1077578059/5000000000) (imul_nn (1752254991/10000000000) (109607059/625000000) pt74.1 hd8.1 (by norm_num)) (imul_nx (-200721587/5000000000) (200721587/5000000000) pt74.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4958266753/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1220666143/1250000000) := sin_encl2 _ (2503/512) (iadd (-4958266753/5000000000) (-1220666143/1250000000) (imul_py (-9845023663/10000000000) (-9836838987/10000000000) pt74.2 hd8.1 (by norm_num)) (imul_px (-71509843/10000000000) (71509843/10000000000) pt74.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1350811817/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (1077578059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4958266753/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1220666143/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (447536139/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (761963061/10000000000) := imul_nn (447536139/10000000000) (761963061/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1753012731/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-3235341633/10000000000) := imul_px (-1753012731/5000000000) (-3235341633/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-83832079/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (814088251/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1685701827/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5314553929/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1438632792010277199/32000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (90086207670821551/2000000000000000) := imul_nn (1438632792010277199/32000000000000000) (90086207670821551/2000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1022333/1048576) (1112707/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2085/2048) (45187/1048576) (by norm_num) hx9
  have hc9r : (4878483179/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808446979/5000000000) := cos_encl2 _ (2085/2048) (isub (4878483179/10000000000) (2808446979/5000000000) (imul_nn (5245251111/10000000000) (2625063013/5000000000) pt75.1 hd9.1 (by norm_num)) (imul_px (-91691983/2500000000) (91691983/2500000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (517299661/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1092148973/1250000000) := sin_encl2 _ (2085/2048) (iadd (517299661/625000000) (1092148973/1250000000) (imul_nn (4251520917/5000000000) (4255472263/5000000000) pt75.2 hd9.1 (by norm_num)) (imul_px (-113123629/5000000000) (113123629/5000000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4878483179/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2808446979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (517299661/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1092148973/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (23722653/156250000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1872298879/10000000000) := imul_nn (23722653/156250000) (1872298879/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2575850153/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2912398651/10000000000) := imul_nn (2575850153/10000000000) (2912398651/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1099089397/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3500475381/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5947253807/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (411347629/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (603047035854895509/12800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (47202994406396229/1000000000000000) := imul_nn (603047035854895509/12800000000000000) (47202994406396229/1000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (1641413/524288) (1688635/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (813/256) (23611/524288) (by norm_num) hx10
  have hc10r : (-5004774951/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9968628071/10000000000) := cos_encl2 _ (813/256) (isub (-5004774951/5000000000) (-9968628071/10000000000) (imul_py (-9994156269/10000000000) (-1248002713/1250000000) pt76.1 hd10.1 (by norm_num)) (imul_nx (-15393633/10000000000) (15393633/10000000000) pt76.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-791900283/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (54304087/5000000000) := sin_encl2 _ (813/256) (iadd (-791900283/10000000000) (54304087/5000000000) (imul_py (-170909683/5000000000) (-341472743/10000000000) pt76.2 hd10.1 (by norm_num)) (imul_nx (-450080917/10000000000) (450080917/10000000000) pt76.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-5004774951/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9968628071/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-791900283/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (54304087/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-126611963/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1466746761/5000000000) := imul_px (-126611963/400000000) (-1466746761/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-125210487/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (34344937/10000000000) := imul_px (-125210487/5000000000) (34344937/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-1033104839/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (566981859/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (5696832833/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8261297517/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (3140043859728239823/64000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (98313706184769783/2000000000000000) := imul_nn (3140043859728239823/64000000000000000) (98313706184769783/2000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (1331923/262144) (1356589/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (5251/1024) (12333/262144) (by norm_num) hx11
  have hc11r : (3601950209/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4467275863/10000000000) := cos_encl2 _ (5251/1024) (isub (3601950209/10000000000) (4467275863/10000000000) (imul_nn (2016189629/5000000000) (2018423407/5000000000) pt77.1 hd11.1 (by norm_num)) (imul_nx (-430429049/10000000000) (430429049/10000000000) pt77.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-9338901957/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8948936499/10000000000) := sin_encl2 _ (5251/1024) (iadd (-9338901957/10000000000) (-8948936499/10000000000) (imul_py (-9148981791/10000000000) (-1827771333/2000000000) pt77.2 hd11.1 (by norm_num)) (imul_px (-94960083/5000000000) (94960083/5000000000) pt77.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (3601950209/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (4467275863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-9338901957/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8948936499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (251905479/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (1346934897/10000000000) := imul_nn (251905479/2500000000) (1346934897/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-112631441/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-2503406217/10000000000) := imul_px (-112631441/400000000) (-2503406217/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-529293881/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (478479189/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (360130851/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (57578913/100000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (6507970515792317997/128000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (101881172641344613/2000000000000000) := imul_nn (6507970515792317997/128000000000000000) (101881172641344613/2000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (605883/1048576) (707909/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1283/2048) (51013/1048576) (by norm_num) hx12
  have hc12r : (3903119369/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4193138971/5000000000) := cos_encl2 _ (1283/2048) (isub (3903119369/5000000000) (4193138971/5000000000) (imul_nn (8091464943/10000000000) (8101051737/10000000000) pt78.1 hd12.1 (by norm_num)) (imul_px (-57045241/2000000000) (57045241/2000000000) pt78.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (5461793243/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (78212003/125000000) := sin_encl2 _ (1283/2048) (iadd (5461793243/10000000000) (78212003/125000000) (imul_nn (1463976923/2500000000) (5862845791/10000000000) pt78.2 hd12.1 (by norm_num)) (imul_px (-394114449/10000000000) (394114449/10000000000) pt78.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (3903119369/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (4193138971/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (5461793243/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (78212003/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (260637287/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (242091137/1000000000) := imul_nn (260637287/1250000000) (242091137/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (364720327/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (903114963/5000000000) := imul_nn (364720327/2500000000) (903114963/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (513255267/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2167414063/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1084982029/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3782060613/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (6717602367189308781/128000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (10516292365595963/200000000000000) := imul_nn (6717602367189308781/128000000000000000) (10516292365595963/200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (1161707/524288) (1214485/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4641/2048) (26389/524288) (by norm_num) hx13
  have hc13r : (-6792770921/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60116911/100000000) := cos_encl2 _ (4641/2048) (isub (-6792770921/10000000000) (-60116911/100000000) (imul_py (-1281257691/2000000000) (-3199086783/5000000000) pt79.1 hd13.1 (by norm_num)) (imul_px (-193241233/5000000000) (193241233/5000000000) pt79.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (367316631/500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (8000954767/10000000000) := sin_encl2 _ (4641/2048) (iadd (367316631/500000000) (8000954767/10000000000) (imul_nn (1533756097/2000000000) (3839253451/5000000000) pt79.2 hd13.1 (by norm_num)) (imul_nx (-64489573/2000000000) (64489573/2000000000) pt79.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6792770921/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-60116911/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (367316631/500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (8000954767/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1883976693/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1538912909/10000000000) := imul_px (-1883976693/10000000000) (-1538912909/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (940281687/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (2219066781/10000000000) := imul_nn (940281687/5000000000) (2219066781/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-857466159/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (2795915217/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (622049149/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (9783188007/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (86396139328248801/1600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (13525168814282779/250000000000000) := imul_nn (86396139328248801/1600000000000000) (13525168814282779/250000000000000) hT hL14 (by norm_num)
  have hx14 := ared 8 (3913389/1048576) (4021587/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (7749/2048) (54099/1048576) (by norm_num) hx14
  have hc14r : (-8317384113/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3844384977/5000000000) := cos_encl2 _ (7749/2048) (isub (-8317384113/10000000000) (-3844384977/5000000000) (imul_py (-2002101567/2500000000) (-7997747799/10000000000) pt80.1 hd14.1 (by norm_num)) (imul_nx (-61795569/2000000000) (61795569/2000000000) pt80.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-6401951573/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1113525683/2000000000) := sin_encl2 _ (7749/2048) (iadd (-6401951573/10000000000) (-1113525683/2000000000) (imul_py (-1197755051/2000000000) (-5980804733/10000000000) pt80.2 hd14.1 (by norm_num)) (imul_nx (-206588159/5000000000) (206588159/5000000000) pt80.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-8317384113/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3844384977/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-6401951573/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1113525683/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-1111457803/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1892239347/10000000000) := imul_px (-1111457803/5000000000) (-1892239347/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-34219889/200000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1370217293/10000000000) := imul_px (-34219889/200000000) (-1370217293/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-616076353/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (90367587/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (56368713/125000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (4206485357/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (7092383476684228749/128000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (433711165020419/7812500000000) := imul_nn (7092383476684228749/128000000000000000) (433711165020419/7812500000000) hT hL15 (by norm_num)
  have hx15 := ared 8 (5393621/1048576) (5504811/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (10643/2048) (55595/1048576) (by norm_num) hx15
  have hc15r : (4180925069/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (5125873269/10000000000) := cos_encl2 _ (10643/2048) (isub (4180925069/10000000000) (5125873269/10000000000) (imul_nn (4650126611/10000000000) (4656671727/10000000000) pt81.1 hd15.1 (by norm_num)) (imul_nx (-234600771/5000000000) (234600771/5000000000) pt81.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1819298771/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4295133199/5000000000) := sin_encl2 _ (10643/2048) (iadd (-1819298771/2000000000) (-4295133199/5000000000) (imul_py (-4424799669/5000000000) (-1767432183/2000000000) pt81.2 hd15.1 (by norm_num)) (imul_px (-246894517/10000000000) (246894517/10000000000) pt81.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4180925069/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5125873269/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1819298771/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4295133199/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (495956567/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (661747769/5000000000) := imul_nn (495956567/5000000000) (661747769/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1174352973/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-15922011/78125000) := imul_px (-1174352973/5000000000) (-15922011/78125000) hp15 hs15 (by norm_num)
  have hS15 : (-2088468631/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (139198213/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (1080395547/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (3187476653/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp83 rp84 h1 h2
  have hx16r : (3630704931771763599/64000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (28419034402966929/500000000000000) := imul_nn (3630704931771763599/64000000000000000) (28419034402966929/500000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (189887/1048576) (303681/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (241/1024) (56897/1048576) (by norm_num) hx16
  have hc16r : (1916695947/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9850853151/10000000000) := cos_encl2 _ (241/1024) (isub (1916695947/2000000000) (9850853151/10000000000) (imul_nn (4855004331/5000000000) (75971283/78125000) pt82.1 hd16.1 (by norm_num)) (imul_px (-126528927/10000000000) (126528927/10000000000) pt82.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1800762323/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2859502283/10000000000) := sin_encl2 _ (241/1024) (iadd (1800762323/10000000000) (2859502283/10000000000) (imul_nn (2328415899/10000000000) (2331848707/10000000000) pt82.2 hd16.1 (by norm_num)) (imul_px (-65956697/1250000000) (65956697/1250000000) pt82.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1916695947/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (9850853151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1800762323/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2859502283/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1098510429/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (2462714463/10000000000) := imul_nn (1098510429/5000000000) (2462714463/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (41282629/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (89359489/1250000000) := imul_nn (41282629/1000000000) (89359489/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (108552227/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4689885871/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (321702173/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (3544914609/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp86 rp87 h1 h2
  have hx17r : (1855046437020191961/32000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (116161747106341551/2000000000000000) := imul_nn (1855046437020191961/32000000000000000) (116161747106341551/2000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 9 (1490579/1048576) (1607021/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3025/2048) (58221/1048576) (by norm_num) hx17
  have hc17r : (381839309/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (372220923/2500000000) := cos_encl2 _ (3025/2048) (isub (381839309/10000000000) (372220923/2500000000) (imul_nn (934640037/10000000000) (234020741/2500000000) pt85.1 hd17.1 (by norm_num)) (imul_px (-69100091/1250000000) (69100091/1250000000) pt85.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9888769263/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (10008065987/10000000000) := sin_encl2 _ (3025/2048) (iadd (9888769263/10000000000) (10008065987/10000000000) (imul_nn (1988148843/2000000000) (1991218207/2000000000) pt85.2 hd17.1 (by norm_num)) (imul_px (-6496869/1250000000) (6496869/1250000000) pt85.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (381839309/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (372220923/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9888769263/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (10008065987/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (16952523/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (361107553/10000000000) := imul_nn (16952523/2000000000) (361107553/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2195158861/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (242731399/1000000000) := imul_nn (2195158861/10000000000) (242731399/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (96657421/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (315687089/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (953755249/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1189642901/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-315687089/1250000000) (-22654083/2500000000) hM hS17 (by norm_num)
  have e2 := imul_nn (975736327/100000000) (48775358941/2500000000) hT hI17 (by norm_num)
  have e3 := icmul (288192891/2000000000) (6138828401/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (96489100443/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (201149647833/10000000000) := iadd (96489100443/10000000000) (201149647833/10000000000) (iadd (23762033997/2500000000) (24376352429/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3955402899/10000000000) (12943170649/1250000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1189642901/2500000000) (-279420483/1250000000) hM hI17 (by norm_num)
  have f3 := icmul (37317700637/10000000000) (4126433783/1000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (-35073571067/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (70986236159/10000000000) := isub (-35073571067/10000000000) (70986236159/10000000000) (isub (6190766763/10000000000) (27075984199/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-180553777/10000000000) (-1589299/400000000) hM hr17 (by norm_num)
  have u2 := imul_nn (44915008257/10000000000) (9951987359/2000000000) hT hi17 (by norm_num)
  have hY := iadd (559180681/125000000) (310751277/62500000) u1 u2 (by norm_num)
  have v1 := imul_nn (1734322567/10000000000) (7402704837/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-242731399/2000000000) (-257245179/2500000000) hM hi17 (by norm_num)
  have hYI := isub (2763303283/10000000000) (1077045229/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-26913/64) (-4188843383789/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (41/32) hT h2s (by norm_num)
  have g1 := imul_py (-151851368343/10000000000) (-35505731903/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (0) (62199921/200000000) hwi hi17 (by norm_num)
  have hZ := iadd (-151851368343/10000000000) (-32395735853/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (462669053/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-1020723459577/10000000000) (-459758833563/5000000000) hw hi17 (by norm_num)
  have hZI := isub (459758833563/5000000000) (102118612863/1000000000) g3 g4 (by norm_num)
  have hPR2 : (7088462883/1000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (178623617967/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-34874312439/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (596883191/80000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7088462883/1000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 17 σ t (1/2) (17/32) (41/2) (4069075/16777216) (7088462883/1000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (2619/128) ≤ t) (h4 : t ≤ (41/2)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2619/128) ≤ t ∧ t ≤ (41/2) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp42 rp43 h1 h2
  have hx2r : (907676232942028833/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (14209517201497097/1000000000000000) := imul_nn (907676232942028833/64000000000000000) (14209517201497097/1000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1694121/1048576) (1722967/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3337/2048) (14423/1048576) (by norm_num) hx2
  have hc2r : (-722959111/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-448278987/10000000000) := cos_encl2 _ (3337/2048) (isub (-722959111/10000000000) (-448278987/10000000000) (imul_py (-2342587/40000000) (-146397837/2500000000) pt68.1 hd2.1 (by norm_num)) (imul_px (-137312361/10000000000) (137312361/10000000000) pt68.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9973836327/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4995445823/5000000000) := sin_encl2 _ (3337/2048) (iadd (9973836327/10000000000) (4995445823/5000000000) (imul_nn (311934119/312500000) (1996567233/2000000000) pt68.2 hd2.1 (by norm_num)) (imul_nx (-8055481/10000000000) (8055481/10000000000) pt68.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-722959111/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-448278987/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9973836327/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4995445823/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-500255237/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-151771037/5000000000) := imul_px (-500255237/10000000000) (-151771037/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1688389963/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1728312081/2500000000) := imul_nn (1688389963/2500000000) (1728312081/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (9499744763/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4848228963/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1688389963/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1728312081/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp44 rp45 h1 h2
  have hx3r : (1438632792009669591/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (45043103835428959/2000000000000000) := imul_nn (1438632792009669591/64000000000000000) (45043103835428959/2000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3805053/1048576) (3850371/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1869/512) (22659/1048576) (by norm_num) hx3
  have hc3r : (-8838571747/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1078250349/1250000000) := cos_encl2 _ (1869/512) (isub (-8838571747/10000000000) (-1078250349/1250000000) (imul_py (-8733306801/10000000000) (-4365633869/5000000000) pt69.1 hd3.1 (by norm_num)) (imul_nx (-52632473/5000000000) (52632473/5000000000) pt69.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-5059999009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1170355063/2500000000) := sin_encl2 _ (1869/512) (iadd (-5059999009/10000000000) (-1170355063/2500000000) (imul_py (-4871278307/10000000000) (-2435070477/5000000000) pt69.2 hd3.1 (by norm_num)) (imul_nx (-94360351/5000000000) (94360351/5000000000) pt69.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8838571747/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1078250349/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-5059999009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1170355063/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-197229349/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4649741257/10000000000) := imul_px (-197229349/400000000) (-4649741257/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1411399289/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-504692461/2000000000) := imul_px (-1411399289/5000000000) (-504692461/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (2284505519/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5046716669/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1965380637/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4389786019/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (1815352465885275501/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (2841903440297599/100000000000000) := imul_nn (1815352465885275501/64000000000000000) (2841903440297599/100000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1694571/524288) (1723029/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (6675/2048) (14229/524288) (by norm_num) hx4
  have hc4r : (-9962697011/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2473827141/2500000000) := cos_encl2 _ (6675/2048) (isub (-9962697011/10000000000) (-2473827141/2500000000) (imul_py (-1986166291/2000000000) (-248179353/250000000) pt70.1 hd4.1 (by norm_num)) (imul_nx (-7966389/2500000000) (7966389/2500000000) pt70.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-288730343/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-904180451/10000000000) := sin_encl2 _ (6675/2048) (iadd (-288730343/2000000000) (-904180451/10000000000) (imul_py (-1174132289/10000000000) (-1173699877/10000000000) pt70.2 hd4.1 (by norm_num)) (imul_nx (-134759713/5000000000) (134759713/5000000000) pt70.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-9962697011/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2473827141/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-288730343/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-904180451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1192539283/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-2268508767/5000000000) := imul_px (-1192539283/2500000000) (-2268508767/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-691223021/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-25910527/625000000) := imul_px (-691223021/10000000000) (-25910527/625000000) hp4 hs4 (by norm_num)
  have hS4 : (-100573047/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (101939827/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3239538253/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3975217587/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp48 rp49 h1 h2
  have hx5r : (4215117892662464373/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (6598695440983459/200000000000000) := imul_nn (4215117892662464373/128000000000000000) (6598695440983459/200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1587795/1048576) (1654189/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1583/1024) (33197/1048576) (by norm_num) hx5
  have hc5r : (-33832367/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (56544631/1000000000) := cos_encl2 _ (1583/1024) (isub (-33832367/5000000000) (56544631/1000000000) (imul_nn (124414203/5000000000) (24895317/1000000000) pt71.1 hd5.1 (by norm_num)) (imul_px (-15824657/500000000) (15824657/500000000) pt71.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (4992004523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2501195569/2500000000) := sin_encl2 _ (1583/1024) (iadd (4992004523/5000000000) (2501195569/2500000000) (imul_nn (4995945343/5000000000) (2499225159/2500000000) pt71.2 hd5.1 (by norm_num)) (imul_px (-197041/250000000) (197041/250000000) pt71.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-33832367/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (56544631/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (4992004523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2501195569/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-28776283/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (30058943/1250000000) := imul_px (-28776283/10000000000) (30058943/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (807540197/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2127403957/5000000000) := imul_nn (807540197/2000000000) (2127403957/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-229922377/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (750170679/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3638619619/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8230025501/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp50 rp51 h1 h2
  have hx6r : (4692618049905829899/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (14692427647677349/400000000000000) := imul_nn (4692618049905829899/128000000000000000) (14692427647677349/400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (171873/32768) (174175/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (5407/1024) (1151/32768) (by norm_num) hx6
  have hc6r : (5079055383/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (354663867/625000000) := cos_encl2 _ (5407/1024) (isub (5079055383/10000000000) (354663867/625000000) (imul_nn (2687589803/5000000000) (5378497649/10000000000) pt72.1 hd6.1 (by norm_num)) (imul_nx (-296124223/10000000000) (296124223/10000000000) pt72.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8619330721/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8236282589/10000000000) := sin_encl2 _ (5407/1024) (iadd (-8619330721/10000000000) (-8236282589/10000000000) (imul_py (-8430407051/10000000000) (-8425206259/10000000000) pt72.2 hd6.1 (by norm_num)) (imul_px (-18892367/1000000000) (18892367/1000000000) pt72.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (5079055383/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (354663867/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8619330721/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8236282589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (926920971/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (273813131/1250000000) := imul_nn (926920971/5000000000) (273813131/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-1663607539/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-3006221623/10000000000) := imul_px (-1663607539/5000000000) (-3006221623/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (324783913/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2940675727/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (24687651/62500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2611901939/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7r : (5096338680373418601/128000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (19945579027826091/500000000000000) := imul_nn (5096338680373418601/128000000000000000) (19945579027826091/500000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (277291/131072) (287317/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4411/2048) (5013/131072) (by norm_num) hx7
  have hc7r : (-5824692939/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5182102399/10000000000) := cos_encl2 _ (4411/2048) (isub (-5824692939/10000000000) (-5182102399/10000000000) (imul_py (-1101082191/2000000000) (-5501384383/10000000000) pt73.1 hd7.1 (by norm_num)) (imul_px (-4988781/156250000) (4988781/156250000) pt73.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (325256567/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8558641431/10000000000) := sin_encl2 _ (4411/2048) (iadd (325256567/400000000) (8558641431/10000000000) (imul_nn (333678999/400000000) (8348080631/10000000000) pt73.2 hd7.1 (by norm_num)) (imul_nx (-263201/12500000) (263201/12500000) pt73.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5824692939/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5182102399/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (325256567/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8558641431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-2071642703/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1734355713/10000000000) := imul_px (-2071642703/10000000000) (-1734355713/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (272143689/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3044014037/10000000000) := imul_nn (272143689/1000000000) (3044014037/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (-223861569/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (603160007/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (133429221/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1653563583/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp54 rp55 h1 h2
  have hx8r : (5446057397657041719/128000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (85257103208909807/2000000000000000) := imul_nn (5446057397657041719/128000000000000000) (85257103208909807/2000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (5083387/1048576) (5168901/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2503/512) (42757/1048576) (by norm_num) hx8
  have hc8r : (1350811817/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1077578059/5000000000) := cos_encl2 _ (2503/512) (isub (1350811817/10000000000) (1077578059/5000000000) (imul_nn (1752254991/10000000000) (109607059/625000000) pt74.1 hd8.1 (by norm_num)) (imul_nx (-200721587/5000000000) (200721587/5000000000) pt74.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4958266753/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1220666143/1250000000) := sin_encl2 _ (2503/512) (iadd (-4958266753/5000000000) (-1220666143/1250000000) (imul_py (-9845023663/10000000000) (-9836838987/10000000000) pt74.2 hd8.1 (by norm_num)) (imul_px (-71509843/10000000000) (71509843/10000000000) pt74.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1350811817/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (1077578059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4958266753/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1220666143/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (3355031/80000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (142804661/2000000000) := imul_nn (3355031/80000000) (142804661/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-3285439959/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-3031786297/10000000000) := imul_px (-3285439959/10000000000) (-3031786297/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-28344263/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1920343319/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3386021091/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2618015809/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp56 rp57 h1 h2
  have hx9r : (1438632792010277199/32000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (90086207670821551/2000000000000000) := imul_nn (1438632792010277199/32000000000000000) (90086207670821551/2000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1022333/1048576) (1112707/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2085/2048) (45187/1048576) (by norm_num) hx9
  have hc9r : (4878483179/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808446979/5000000000) := cos_encl2 _ (2085/2048) (isub (4878483179/10000000000) (2808446979/5000000000) (imul_nn (5245251111/10000000000) (2625063013/5000000000) pt75.1 hd9.1 (by norm_num)) (imul_px (-91691983/2500000000) (91691983/2500000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (517299661/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1092148973/1250000000) := sin_encl2 _ (2085/2048) (iadd (517299661/625000000) (1092148973/1250000000) (imul_nn (4251520917/5000000000) (4255472263/5000000000) pt75.2 hd9.1 (by norm_num)) (imul_px (-113123629/5000000000) (113123629/5000000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4878483179/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2808446979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (517299661/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1092148973/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (177187531/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (349610973/2000000000) := imul_nn (177187531/1250000000) (349610973/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (300614913/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1359567291/5000000000) := imul_nn (300614913/1250000000) (1359567291/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (277831197/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (458549773/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1158188079/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (39775831/50000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp58 rp59 h1 h2
  have hx10r : (603047035854895509/12800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (47202994406396229/1000000000000000) := imul_nn (603047035854895509/12800000000000000) (47202994406396229/1000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (1641413/524288) (1688635/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (813/256) (23611/524288) (by norm_num) hx10
  have hc10r : (-5004774951/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9968628071/10000000000) := cos_encl2 _ (813/256) (isub (-5004774951/5000000000) (-9968628071/10000000000) (imul_py (-9994156269/10000000000) (-1248002713/1250000000) pt76.1 hd10.1 (by norm_num)) (imul_nx (-15393633/10000000000) (15393633/10000000000) pt76.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-791900283/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (54304087/5000000000) := sin_encl2 _ (813/256) (iadd (-791900283/10000000000) (54304087/5000000000) (imul_py (-170909683/5000000000) (-341472743/10000000000) pt76.2 hd10.1 (by norm_num)) (imul_nx (-450080917/10000000000) (450080917/10000000000) pt76.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-5004774951/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9968628071/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-791900283/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (54304087/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1472769339/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2729827037/10000000000) := imul_px (-1472769339/5000000000) (-2729827037/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-116517373/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (7990109/2500000000) := imul_px (-116517373/5000000000) (7990109/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (-1556382693/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (938571147/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (5557905649/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1996781659/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp60 rp61 h1 h2
  have hx11r : (3140043859728239823/64000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (98313706184769783/2000000000000000) := imul_nn (3140043859728239823/64000000000000000) (98313706184769783/2000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (1331923/262144) (1356589/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (5251/1024) (12333/262144) (by norm_num) hx11
  have hc11r : (3601950209/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4467275863/10000000000) := cos_encl2 _ (5251/1024) (isub (3601950209/10000000000) (4467275863/10000000000) (imul_nn (2016189629/5000000000) (2018423407/5000000000) pt77.1 hd11.1 (by norm_num)) (imul_nx (-430429049/10000000000) (430429049/10000000000) pt77.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-9338901957/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8948936499/10000000000) := sin_encl2 _ (5251/1024) (iadd (-9338901957/10000000000) (-8948936499/10000000000) (imul_py (-9148981791/10000000000) (-1827771333/2000000000) pt77.2 hd11.1 (by norm_num)) (imul_px (-94960083/5000000000) (94960083/5000000000) pt77.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (3601950209/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (4467275863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-9338901957/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8948936499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (233719053/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (624846209/5000000000) := imul_nn (233719053/2500000000) (624846209/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (-1306249639/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-2322671711/10000000000) := imul_px (-1306249639/5000000000) (-2322671711/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-621506481/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (437652713/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2945406371/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (226578197/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp62 rp63 h1 h2
  have hx12r : (6507970515792317997/128000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (101881172641344613/2000000000000000) := imul_nn (6507970515792317997/128000000000000000) (101881172641344613/2000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (605883/1048576) (707909/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1283/2048) (51013/1048576) (by norm_num) hx12
  have hc12r : (3903119369/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4193138971/5000000000) := cos_encl2 _ (1283/2048) (isub (3903119369/5000000000) (4193138971/5000000000) (imul_nn (8091464943/10000000000) (8101051737/10000000000) pt78.1 hd12.1 (by norm_num)) (imul_px (-57045241/2000000000) (57045241/2000000000) pt78.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (5461793243/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (78212003/125000000) := sin_encl2 _ (1283/2048) (iadd (5461793243/10000000000) (78212003/125000000) (imul_nn (1463976923/2500000000) (5862845791/10000000000) pt78.2 hd12.1 (by norm_num)) (imul_px (-394114449/10000000000) (394114449/10000000000) pt78.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (3903119369/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (4193138971/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (5461793243/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (78212003/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (964655269/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (1120016563/5000000000) := imul_nn (964655269/5000000000) (1120016563/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (337470311/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1632107/9765625) := imul_nn (337470311/2500000000) (1632107/9765625) hp12 hs12 (by norm_num)
  have hS12 : (1307804057/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4428296691/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (859057523/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7335732493/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp64 rp65 h1 h2
  have hx13r : (6717602367189308781/128000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (10516292365595963/200000000000000) := imul_nn (6717602367189308781/128000000000000000) (10516292365595963/200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (1161707/524288) (1214485/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4641/2048) (26389/524288) (by norm_num) hx13
  have hc13r : (-6792770921/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60116911/100000000) := cos_encl2 _ (4641/2048) (isub (-6792770921/10000000000) (-60116911/100000000) (imul_py (-1281257691/2000000000) (-3199086783/5000000000) pt79.1 hd13.1 (by norm_num)) (imul_px (-193241233/5000000000) (193241233/5000000000) pt79.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (367316631/500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (8000954767/10000000000) := sin_encl2 _ (4641/2048) (iadd (367316631/500000000) (8000954767/10000000000) (imul_nn (1533756097/2000000000) (3839253451/5000000000) pt79.2 hd13.1 (by norm_num)) (imul_nx (-64489573/2000000000) (64489573/2000000000) pt79.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6792770921/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-60116911/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (367316631/500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (8000954767/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-434715243/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1420375869/10000000000) := imul_px (-434715243/2500000000) (-1420375869/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (1735710203/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (2048140317/10000000000) := imul_nn (1735710203/10000000000) (2048140317/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-86211383/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1503960411/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3015498909/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (938387281/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp66 rp67 h1 h2
  have hx14r : (86396139328248801/1600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (13525168814282779/250000000000000) := imul_nn (86396139328248801/1600000000000000) (13525168814282779/250000000000000) hT hL14 (by norm_num)
  have hx14 := ared 8 (3913389/1048576) (4021587/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (7749/2048) (54099/1048576) (by norm_num) hx14
  have hc14r : (-8317384113/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3844384977/5000000000) := cos_encl2 _ (7749/2048) (isub (-8317384113/10000000000) (-3844384977/5000000000) (imul_py (-2002101567/2500000000) (-7997747799/10000000000) pt80.1 hd14.1 (by norm_num)) (imul_nx (-61795569/2000000000) (61795569/2000000000) pt80.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-6401951573/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1113525683/2000000000) := sin_encl2 _ (7749/2048) (iadd (-6401951573/10000000000) (-1113525683/2000000000) (imul_py (-1197755051/2000000000) (-5980804733/10000000000) pt80.2 hd14.1 (by norm_num)) (imul_nx (-206588159/5000000000) (206588159/5000000000) pt80.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-8317384113/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3844384977/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-6401951573/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1113525683/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-1023473237/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-871223531/5000000000) := imul_px (-1023473237/5000000000) (-871223531/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1575549719/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-315437249/2500000000) := imul_px (-1575549719/10000000000) (-315437249/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-2478003389/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (7909211/62500000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (4455448099/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (4061061907/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp88 rp89 h1 h2
  have hx15r : (7092383476684228749/128000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (433711165020419/7812500000000) := imul_nn (7092383476684228749/128000000000000000) (433711165020419/7812500000000) hT hL15 (by norm_num)
  have hx15 := ared 8 (5393621/1048576) (5504811/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (10643/2048) (55595/1048576) (by norm_num) hx15
  have hc15r : (4180925069/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (5125873269/10000000000) := cos_encl2 _ (10643/2048) (isub (4180925069/10000000000) (5125873269/10000000000) (imul_nn (4650126611/10000000000) (4656671727/10000000000) pt81.1 hd15.1 (by norm_num)) (imul_nx (-234600771/5000000000) (234600771/5000000000) pt81.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1819298771/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4295133199/5000000000) := sin_encl2 _ (10643/2048) (iadd (-1819298771/2000000000) (-4295133199/5000000000) (imul_py (-4424799669/5000000000) (-1767432183/2000000000) pt81.2 hd15.1 (by norm_num)) (imul_px (-246894517/10000000000) (246894517/10000000000) pt81.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4180925069/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5125873269/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1819298771/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4295133199/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (911424697/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1216101061/10000000000) := imul_nn (911424697/10000000000) (1216101061/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-2158121211/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-468160803/2500000000) := imul_px (-2158121211/10000000000) (-468160803/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-391644673/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2481574821/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (287165861/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (3124740301/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (-581619099/5000000000) (367166881/5000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (2937841367/625000000) (128114352341/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (2734274091/2000000000) (3648303183/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (59513594129/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (73545101009/5000000000) := iadd (59513594129/10000000000) (73545101009/5000000000) (iadd (22921111837/5000000000) (128848686103/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-16057431593/5000000000) (50872283831/10000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-2929444033/10000000000) (-1005080513/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-6474363633/2000000000) (-1404482409/500000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (-3020134493/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (86173546029/10000000000) := isub (-3020134493/10000000000) (86173546029/10000000000) (isub (-31109782673/10000000000) (6725215983/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-570047373/10000000000) (-24921769/625000000) hM hr15 (by norm_num)
  have u2 := imul_px (-22120742413/5000000000) (-957900893/250000000) hT hi15 (by norm_num)
  have hY := iadd (-44811532199/10000000000) (-4839348003/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (18648603761/10000000000) (24930071751/10000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (163856281/2000000000) (505809659/5000000000) hM hi15 (by norm_num)
  have hYI := isub (17636984443/10000000000) (12055395173/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-215303/512) (-4188823852539/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (12788085937/10000000000) (41/16) hT h2s (by norm_num)
  have g1 := imul_py (-511387122533/10000000000) (-190889875529/5000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-1382546401/2500000000) (-299344029/1250000000) hwi hi15 (by norm_num)
  have hZ := iadd (-516917308137/10000000000) (-38417450329/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (233107547/2000000000) (3116258969/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (196104313843/2500000000) (907519474789/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-453176968527/5000000000) (-781300996403/10000000000) g3 g4 (by norm_num)
  have hPR2 : (37999611659/5000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (83680832661/5000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-20110829317/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (73014492717/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (37999611659/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 15 σ t (17/32) (9/16) (41/2) (1990177/8388608) (37999611659/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1307/64) ≤ t) (h4 : t ≤ (2619/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1307/64) ≤ t ∧ t ≤ (2619/128) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp90 rp91 h1 h2
  have hx2r : (452971682495315649/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (907676232944412123/64000000000000000) := imul_nn (452971682495315649/32000000000000000) (907676232944412123/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (416545/262144) (423647/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1641/1024) (3551/262144) (by norm_num) hx2
  have hc2r : (-90553143/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-181953273/10000000000) := cos_encl2 _ (1641/1024) (isub (-90553143/2000000000) (-181953273/10000000000) (imul_py (-158687027/5000000000) (-158672467/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-135391661/10000000000) (135391661/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4994873131/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999261563/10000000000) := sin_encl2 _ (1641/1024) (iadd (4994873131/5000000000) (9999261563/10000000000) (imul_nn (312313919/312500000) (9994962417/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2149573/5000000000) (2149573/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-90553143/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-181953273/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4994873131/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9999261563/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-306580297/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-117982071/10000000000) := imul_px (-306580297/10000000000) (-117982071/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (6477547461/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3385389481/5000000000) := imul_nn (6477547461/10000000000) (3385389481/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (9693419703/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (9882017929/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (6477547461/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3385389481/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp92 rp93 h1 h2
  have hx3r : (717943130644000823/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2877265584024108381/128000000000000000) := imul_nn (717943130644000823/32000000000000000) (2877265584024108381/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (939985/262144) (951343/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (1847/512) (5679/262144) (by norm_num) hx3
  have hc3r : (-2257949879/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8835092271/10000000000) := cos_encl2 _ (1847/512) (isub (-2257949879/2500000000) (-8835092271/10000000000) (imul_py (-4467247083/5000000000) (-8932397621/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-1946107/200000000) (1946107/200000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-73206127/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4297030339/10000000000) := sin_encl2 _ (1847/512) (iadd (-73206127/156250000) (-4297030339/10000000000) (imul_py (-561454779/1250000000) (-898116847/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-24194237/1250000000) (24194237/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2257949879/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8835092271/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-73206127/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4297030339/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4868483709/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2223208307/5000000000) := imul_px (-4868483709/10000000000) (-2223208307/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1262748443/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1081278299/5000000000) := imul_px (-1262748443/5000000000) (-1081278299/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2412467997/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1087120263/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (158082023/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1152055591/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp94 rp95 h1 h2
  have hx4r : (905943364991239053/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (181535246588766141/6400000000000000) := imul_nn (905943364991239053/32000000000000000) (181535246588766141/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (416545/131072) (423647/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (1641/512) (3551/131072) (by norm_num) hx4
  have hc4r : (-1249630333/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9959004337/10000000000) := cos_encl2 _ (1641/512) (isub (-1249630333/1250000000) (-9959004337/10000000000) (imul_py (-9979854743/10000000000) (-4988096129/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-17187921/10000000000) (17187921/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-226200593/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-363821493/10000000000) := sin_encl2 _ (1641/512) (iadd (-226200593/2500000000) (-363821493/10000000000) (imul_py (-634428347/10000000000) (-317097759/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-10814961/400000000) (10814961/400000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-1249630333/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9959004337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-226200593/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-363821493/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-458366579/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-41872441/100000000) := imul_px (-458366579/1000000000) (-41872441/100000000) hp4 hc4 (by norm_num)
  have hi4 : (-82970771/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-76484021/5000000000) := imul_px (-82970771/2000000000) (-76484021/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (60317551/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (249671443/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (44214959/125000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2227627161/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp96 rp97 h1 h2
  have hx5r : (2103535351550149269/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (421511789266723881/12800000000000000) := imul_nn (2103535351550149269/64000000000000000) (421511789266723881/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (380583/262144) (397145/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (1519/1024) (8281/262144) (by norm_num) hx5
  have hc5r : (111548357/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (118755607/1000000000) := cos_encl2 _ (1519/1024) (isub (111548357/2000000000) (118755607/1000000000) (imul_nn (872431169/10000000000) (436433343/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-39336173/1250000000) (39336173/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (2482322119/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9989405779/10000000000) := sin_encl2 _ (1519/1024) (iadd (2482322119/2500000000) (9989405779/10000000000) (imul_nn (4978430953/5000000000) (9961832349/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-2757343/1000000000) (2757343/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (111548357/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (118755607/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (2482322119/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9989405779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (203974917/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (24013399/500000000) := imul_nn (203974917/10000000000) (24013399/500000000) hp5 hc5 (by norm_num)
  have hi5 : (3631296511/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1009971623/2500000000) := imul_nn (3631296511/10000000000) (1009971623/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (445245121/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (345725039/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7168493231/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4247570407/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp98 rp99 h1 h2
  have hx6r : (2341829626279847147/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (938523609982121391/25600000000000000) := imul_nn (2341829626279847147/64000000000000000) (938523609982121391/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (1356533/262144) (1374987/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5335/1024) (9227/262144) (by norm_num) hx6
  have hc6r : (2230337189/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5082235383/10000000000) := cos_encl2 _ (5335/1024) (isub (2230337189/5000000000) (5082235383/10000000000) (imul_nn (2384988283/5000000000) (954586639/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-77325547/2500000000) (77325547/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-895543911/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8613998241/10000000000) := sin_encl2 _ (5335/1024) (iadd (-895543911/1000000000) (-8613998241/10000000000) (imul_py (-8787440397/10000000000) (-4390998477/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-167998713/10000000000) (167998713/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2230337189/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (5082235383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-895543911/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8613998241/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1455646047/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (37100083/200000000) := imul_nn (1455646047/10000000000) (37100083/200000000) hp6 hc6 (by norm_num)
  have hi6 : (-3268714543/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2810994803/10000000000) := imul_px (-3268714543/10000000000) (-2810994803/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (59402849/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (716725869/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (30467021/78125000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5684146011/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp100 rp101 h1 h2
  have hx7r : (2543304564814073353/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1274084670094549569/32000000000000000) := imul_nn (2543304564814073353/64000000000000000) (1274084670094549569/32000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2139113/1048576) (2219031/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (133/64) (39959/1048576) (by norm_num) hx7
  have hc7r : (-648940169/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90436667/200000000) := cos_encl2 _ (133/64) (isub (-648940169/1250000000) (-90436667/200000000) (imul_py (-4858441221/10000000000) (-4854913481/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-333080131/10000000000) (333080131/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4274481693/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8925599589/10000000000) := sin_encl2 _ (133/64) (iadd (4274481693/5000000000) (8925599589/10000000000) (imul_nn (8734108243/10000000000) (2185113683/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-185144857/10000000000) (185144857/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-648940169/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-90436667/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4274481693/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8925599589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-868754807/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-167508967/1250000000) := imul_px (-868754807/5000000000) (-167508967/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (506707051/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2987239009/10000000000) := imul_nn (506707051/2000000000) (2987239009/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (81690777/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2243557609/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6433313943/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (433569251/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp102 rp103 h1 h2
  have hx8r : (2717830094974323607/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5446057397661824013/128000000000000000) := imul_nn (2717830094974323607/64000000000000000) (5446057397661824013/128000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (1249635/262144) (1270941/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (4923/1024) (10653/262144) (by norm_num) hx8
  have hc8r : (272759913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (677690963/5000000000) := cos_encl2 _ (4923/1024) (isub (272759913/5000000000) (677690963/5000000000) (imul_nn (950058309/10000000000) (950843443/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-404538483/10000000000) (404538483/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4996666273/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9907832037/10000000000) := sin_encl2 _ (4923/1024) (iadd (-4996666273/5000000000) (-9907832037/10000000000) (imul_py (-4977346099/5000000000) (-1989294477/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-9660087/2500000000) (9660087/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (272759913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (677690963/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4996666273/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9907832037/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (148723301/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (52599767/1250000000) := imul_nn (148723301/10000000000) (52599767/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-1551288099/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2701140123/10000000000) := imul_px (-1551288099/5000000000) (-2701140123/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (62420971/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (532871149/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (666147549/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5970244897/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp104 rp105 h1 h2
  have hx9r : (717943130644304047/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (5754531168045893709/128000000000000000) := imul_nn (717943130644304047/16000000000000000) (5754531168045893709/128000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (466167/524288) (511241/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1909/2048) (22537/524288) (by norm_num) hx9
  have hc9r : (1122124597/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3153195271/5000000000) := cos_encl2 _ (1909/2048) (isub (1122124597/2000000000) (3153195271/5000000000) (imul_nn (238230119/400000000) (745157569/1250000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-34512999/1000000000) (34512999/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (3882620223/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4142579403/5000000000) := sin_encl2 _ (1909/2048) (iadd (3882620223/5000000000) (4142579403/5000000000) (imul_nn (8021490693/10000000000) (8028908559/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-256250247/10000000000) (256250247/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1122124597/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3153195271/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (3882620223/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4142579403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (355262451/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (916198643/5000000000) := imul_nn (355262451/2500000000) (916198643/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1966767941/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1203676049/5000000000) := imul_nn (1966767941/10000000000) (1203676049/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1733154659/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4496753031/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2648752843/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1675519399/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp106 rp107 h1 h2
  have hx10r : (300947871654199477/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3015235179276871311/64000000000000000) := imul_nn (300947871654199477/6400000000000000) (3015235179276871311/64000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (99641/32768) (102599/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (395/128) (1479/32768) (by norm_num) hx10
  have hc10r : (-5004811891/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2487309739/2500000000) := cos_encl2 _ (395/128) (isub (-5004811891/5000000000) (-2487309739/2500000000) (imul_py (-9984516517/10000000000) (-9974346221/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-5021453/2000000000) (5021453/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1313019/125000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (251730097/2500000000) := sin_encl2 _ (395/128) (iadd (1313019/125000000) (251730097/2500000000) (imul_nn (277848823/5000000000) (278132131/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-225328063/5000000000) (225328063/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-5004811891/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2487309739/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1313019/125000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (251730097/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-68526409/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-589833663/2500000000) := imul_px (-68526409/250000000) (-589833663/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (24909251/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (27573719/1000000000) := imul_nn (24909251/10000000000) (27573719/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (-1007901701/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2137418379/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (5322414937/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1730666837/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp108 rp109 h1 h2
  have hx11r : (1567024560773123119/32000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6280087719461269797/128000000000000000) := imul_nn (1567024560773123119/32000000000000000) (6280087719461269797/128000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (2614737/524288) (2663983/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (5155/1024) (24623/524288) (by norm_num) hx11
  have hc11r : (2713630891/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (902049591/2500000000) := cos_encl2 _ (5155/1024) (isub (2713630891/10000000000) (902049591/2500000000) (imul_nn (126366827/400000000) (158132929/500000000) pt27.1 hd11.1 (by norm_num)) (imul_nx (-55692473/1250000000) (55692473/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-4817619569/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-186554211/200000000) := sin_encl2 _ (5155/1024) (iadd (-4817619569/5000000000) (-186554211/200000000) (imul_py (-9486705999/10000000000) (-9476243689/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-148533139/10000000000) (148533139/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (2713630891/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (902049591/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-4817619569/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-186554211/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (303144753/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (936498979/10000000000) := imul_nn (303144753/5000000000) (936498979/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-500160507/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-260503973/1250000000) := imul_px (-500160507/2000000000) (-260503973/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (-80322439/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1536958679/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1410806201/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6569302401/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp110 rp111 h1 h2
  have hx12r : (3247772991271691341/64000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (6507970515797110767/128000000000000000) := imul_nn (3247772991271691341/64000000000000000) (6507970515797110767/128000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (503889/1048576) (606127/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (271/512) (51119/1048576) (by norm_num) hx12
  have hc12r : (8375209811/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (887777923/1000000000) := cos_encl2 _ (271/512) (isub (8375209811/10000000000) (887777923/1000000000) (imul_nn (8621365937/10000000000) (134869111/156250000) pt30.1 hd12.1 (by norm_num)) (imul_px (-123078063/5000000000) (123078063/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (2311233093/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (5470064751/10000000000) := sin_encl2 _ (271/512) (iadd (2311233093/5000000000) (5470064751/10000000000) (imul_nn (2521632693/5000000000) (5049265551/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_px (-525999/12500000) (525999/12500000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (8375209811/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (887777923/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (2311233093/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5470064751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (1772176971/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (219414423/1000000000) := imul_nn (1772176971/10000000000) (219414423/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (978104227/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1351927177/10000000000) := imul_nn (978104227/10000000000) (1351927177/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (171320597/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1317015397/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3799716629/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3960614789/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp112 rp113 h1 h2
  have hx13r : (3352388810201002893/64000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (671760236719410417/12800000000000000) := imul_nn (3352388810201002893/64000000000000000) (671760236719410417/12800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (277251/131072) (290429/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4435/2048) (6589/131072) (by norm_num) hx13
  have hc13r : (-3009623229/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1294848407/2500000000) := cos_encl2 _ (4435/2048) (isub (-3009623229/5000000000) (-1294848407/2500000000) (imul_py (-1400714941/2500000000) (-2797890161/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-208193347/5000000000) (208193347/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (7990870253/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (342585943/400000000) := sin_encl2 _ (4435/2048) (iadd (7990870253/10000000000) (342585943/400000000) (imul_nn (1654505293/2000000000) (8282992363/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-70414053/2500000000) (70414053/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3009623229/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1294848407/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (7990870253/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (342585943/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-35554069/250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1042470983/10000000000) := imul_px (-35554069/250000000) (-1042470983/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (321668943/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (2023562973/10000000000) := imul_nn (321668943/2000000000) (2023562973/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1612437/312500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (845118121/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (169001917/312500000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (9944792551/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp114 rp115 h1 h2
  have hx14r : (43115599122573953/800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (863961393283087761/16000000000000000) := imul_nn (43115599122573953/800000000000000) (863961393283087761/16000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 8 (3805293/1048576) (3913619/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (3769/1024) (54163/1048576) (by norm_num) hx14
  have hc14r : (-2211754229/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4152624519/5000000000) := cos_encl2 _ (3769/1024) (isub (-2211754229/2500000000) (-4152624519/5000000000) (imul_py (-8581857337/10000000000) (-8570408617/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-265159579/10000000000) (265159579/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-557667917/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-117081469/250000000) := sin_encl2 _ (3769/1024) (iadd (-557667917/1000000000) (-117081469/250000000) (imul_py (-1026678619/2000000000) (-1025308967/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-17731443/400000000) (17731443/400000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-2211754229/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4152624519/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-557667917/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-117081469/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-100246717/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1595960997/10000000000) := imul_px (-100246717/500000000) (-1595960997/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-631900881/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-899948729/10000000000) := imul_px (-631900881/5000000000) (-899948729/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-514133081/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (328703701/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (2072129791/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (4522421911/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp116 rp117 h1 h2
  have hx15r : (3539421612839361197/64000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (27704622955816521/500000000000000) := imul_nn (3539421612839361197/64000000000000000) (27704622955816521/500000000000000) hT hL15 (by norm_num)
  have hx15 := ared 8 (2641293/524288) (2696819/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (5213/1024) (27763/524288) (by norm_num) hx15
  have hc15r : (79934561/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1046675613/2500000000) := cos_encl2 _ (5213/1024) (isub (79934561/250000000) (1046675613/2500000000) (imul_nn (3689452419/10000000000) (3694632473/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-492069979/10000000000) (492069979/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2372024493/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1816756087/2000000000) := sin_encl2 _ (5213/1024) (iadd (-2372024493/2500000000) (-1816756087/2000000000) (imul_py (-4646226719/5000000000) (-9279424969/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-97822267/5000000000) (97822267/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (79934561/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1046675613/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2372024493/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1816756087/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (588487461/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (57042837/625000000) := imul_nn (588487461/10000000000) (57042837/625000000) hp15 hc15 (by norm_num)
  have hi15 : (-25854621/125000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1671895991/10000000000) := imul_px (-25854621/125000000) (-1671895991/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1468044863/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (708463/2000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (1037944951/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (7372947831/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp119 rp120 h1 h2
  have hx16r : (1811886729983083247/32000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1815352465887082611/32000000000000000) := imul_nn (1811886729983083247/32000000000000000) (1815352465887082611/32000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (76321/1048576) (189919/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (65/512) (56799/1048576) (by norm_num) hx16
  have hc16r : (9836386961/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9988105771/10000000000) := cos_encl2 _ (65/512) (isub (9836386961/10000000000) (9988105771/10000000000) (imul_nn (2476242509/2500000000) (1239940337/1250000000) pt118.1 hd16.1 (by norm_num)) (imul_px (-2743323/400000000) (2743323/400000000) pt118.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (726948107/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (901721003/5000000000) := sin_encl2 _ (65/512) (iadd (726948107/10000000000) (901721003/5000000000) (imul_nn (316066577/2500000000) (253224761/2000000000) pt118.2 hd16.1 (by norm_num)) (imul_px (-537318201/10000000000) (537318201/10000000000) pt118.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (9836386961/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (9988105771/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (726948107/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (901721003/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (869421169/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (2099742253/10000000000) := imul_nn (869421169/5000000000) (2099742253/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (64253681/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (379127281/10000000000) := imul_nn (64253681/5000000000) (379127281/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (10831899/400000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (5642057253/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (137774829/625000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (969009389/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-2468400049/10000000000) (-101549053/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (360143403/80000000) (79307362181/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (869421169/312500000) (2099742253/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (35185501367/5000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (192109051357/10000000000) := iadd (35185501367/5000000000) (192109051357/10000000000) (iadd (21274762663/5000000000) (158513175309/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (691274023/1250000000) (57720890413/5000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-1695766431/5000000000) (-413324487/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (64253681/312500000) (379127281/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (145402331/5000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (14597149487/1250000000) := isub (145402331/5000000000) (14597149487/1250000000) (isub (3178420579/5000000000) (14854164211/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-229659309/2500000000) (-163016469/2500000000) hM hr16 (by norm_num)
  have u2 := imul_nn (2624361283/10000000000) (3878649801/5000000000) hT hi16 (by norm_num)
  have hY := iadd (1705724047/10000000000) (3552616863/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (35510420871/10000000000) (8592539001/2000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-82934093/5000000000) (-2409513/500000000) hM hi16 (by norm_num)
  have hYI := isub (35558611131/10000000000) (43128563191/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-418923400879/1000000000) (-1043159790039/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (1307/512) (2619/512) hT h2s (by norm_num)
  have g1 := imul_py (-879631165597/10000000000) (-725556163287/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (8201129/250000000) (1939324901/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-879303120437/10000000000) (-361808419193/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (277425163/625000000) (1342584219/1250000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-158825289923/10000000000) (-3351342819/625000000) hw hi16 (by norm_num)
  have hZI := isub (1814383991/312500000) (6782638547/400000000) g3 g4 (by norm_num)
  have hPR2 : (31119341059/5000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (37497470327/2000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-20971079603/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (12485130799/1250000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (31119341059/5000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 16 σ t (9/16) (5/8) (2619/128) (1763489/8388608) (31119341059/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (2619/128) ≤ t) (h4 : t ≤ (41/2)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2619/128) ≤ t ∧ t ≤ (41/2) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp121 rp122 h1 h2
  have hx2r : (907676232942028833/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (14209517201497097/1000000000000000) := imul_nn (907676232942028833/64000000000000000) (14209517201497097/1000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1694121/1048576) (1722967/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3337/2048) (14423/1048576) (by norm_num) hx2
  have hc2r : (-722959111/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-448278987/10000000000) := cos_encl2 _ (3337/2048) (isub (-722959111/10000000000) (-448278987/10000000000) (imul_py (-2342587/40000000) (-146397837/2500000000) pt68.1 hd2.1 (by norm_num)) (imul_px (-137312361/10000000000) (137312361/10000000000) pt68.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9973836327/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4995445823/5000000000) := sin_encl2 _ (3337/2048) (iadd (9973836327/10000000000) (4995445823/5000000000) (imul_nn (311934119/312500000) (1996567233/2000000000) pt68.2 hd2.1 (by norm_num)) (imul_nx (-8055481/10000000000) (8055481/10000000000) pt68.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-722959111/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-448278987/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9973836327/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4995445823/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-489535783/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-297037797/10000000000) := imul_px (-489535783/10000000000) (-297037797/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (6608845077/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (6765111457/10000000000) := imul_nn (6608845077/10000000000) (6765111457/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (9510464217/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (9702962203/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (6608845077/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (6765111457/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp123 rp124 h1 h2
  have hx3r : (1438632792009669591/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (45043103835428959/2000000000000000) := imul_nn (1438632792009669591/64000000000000000) (45043103835428959/2000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3805053/1048576) (3850371/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1869/512) (22659/1048576) (by norm_num) hx3
  have hc3r : (-8838571747/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1078250349/1250000000) := cos_encl2 _ (1869/512) (isub (-8838571747/10000000000) (-1078250349/1250000000) (imul_py (-8733306801/10000000000) (-4365633869/5000000000) pt69.1 hd3.1 (by norm_num)) (imul_nx (-52632473/5000000000) (52632473/5000000000) pt69.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-5059999009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1170355063/2500000000) := sin_encl2 _ (1869/512) (iadd (-5059999009/10000000000) (-1170355063/2500000000) (imul_py (-4871278307/10000000000) (-2435070477/5000000000) pt69.2 hd3.1 (by norm_num)) (imul_nx (-94360351/5000000000) (94360351/5000000000) pt69.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8838571747/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1078250349/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-5059999009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1170355063/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4764326587/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4492817073/10000000000) := imul_px (-4764326587/10000000000) (-4492817073/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2727532061/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2438297939/10000000000) := imul_px (-2727532061/10000000000) (-2438297939/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (474613763/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (521014513/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (485164127/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2163406759/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp125 rp126 h1 h2
  have hx4r : (1815352465885275501/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (2841903440297599/100000000000000) := imul_nn (1815352465885275501/64000000000000000) (2841903440297599/100000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1694571/524288) (1723029/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (6675/2048) (14229/524288) (by norm_num) hx4
  have hc4r : (-9962697011/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2473827141/2500000000) := cos_encl2 _ (6675/2048) (isub (-9962697011/10000000000) (-2473827141/2500000000) (imul_py (-1986166291/2000000000) (-248179353/250000000) pt70.1 hd4.1 (by norm_num)) (imul_nx (-7966389/2500000000) (7966389/2500000000) pt70.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-288730343/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-904180451/10000000000) := sin_encl2 _ (6675/2048) (iadd (-288730343/2000000000) (-904180451/10000000000) (imul_py (-1174132289/10000000000) (-1173699877/10000000000) pt70.2 hd4.1 (by norm_num)) (imul_nx (-134759713/5000000000) (134759713/5000000000) pt70.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-9962697011/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2473827141/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-288730343/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-904180451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-4567918233/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-4344662809/10000000000) := imul_px (-4567918233/10000000000) (-4344662809/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-661917449/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-99248021/2500000000) := imul_px (-661917449/10000000000) (-99248021/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (178219397/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (865482321/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3219395567/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1964910717/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp127 rp128 h1 h2
  have hx5r : (4215117892662464373/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (6598695440983459/200000000000000) := imul_nn (4215117892662464373/128000000000000000) (6598695440983459/200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1587795/1048576) (1654189/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1583/1024) (33197/1048576) (by norm_num) hx5
  have hc5r : (-33832367/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (56544631/1000000000) := cos_encl2 _ (1583/1024) (isub (-33832367/5000000000) (56544631/1000000000) (imul_nn (124414203/5000000000) (24895317/1000000000) pt71.1 hd5.1 (by norm_num)) (imul_px (-15824657/500000000) (15824657/500000000) pt71.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (4992004523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2501195569/2500000000) := sin_encl2 _ (1583/1024) (iadd (4992004523/5000000000) (2501195569/2500000000) (imul_nn (4995945343/5000000000) (2499225159/2500000000) pt71.2 hd5.1 (by norm_num)) (imul_px (-197041/250000000) (197041/250000000) pt71.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-33832367/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (56544631/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (4992004523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2501195569/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3420597/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (57169039/2500000000) := imul_px (-3420597/1250000000) (57169039/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (479955923/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (404610501/1000000000) := imul_nn (479955923/1250000000) (404610501/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (150854621/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1094158477/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7059042951/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1993981611/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp129 rp130 h1 h2
  have hx6r : (4692618049905829899/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (14692427647677349/400000000000000) := imul_nn (4692618049905829899/128000000000000000) (14692427647677349/400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (171873/32768) (174175/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (5407/1024) (1151/32768) (by norm_num) hx6
  have hc6r : (5079055383/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (354663867/625000000) := cos_encl2 _ (5407/1024) (isub (5079055383/10000000000) (354663867/625000000) (imul_nn (2687589803/5000000000) (5378497649/10000000000) pt72.1 hd6.1 (by norm_num)) (imul_nx (-296124223/10000000000) (296124223/10000000000) pt72.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8619330721/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8236282589/10000000000) := sin_encl2 _ (5407/1024) (iadd (-8619330721/10000000000) (-8236282589/10000000000) (imul_py (-8430407051/10000000000) (-8425206259/10000000000) pt72.2 hd6.1 (by norm_num)) (imul_px (-18892367/1000000000) (18892367/1000000000) pt72.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (5079055383/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (354663867/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8619330721/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8236282589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (876446673/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2071223847/10000000000) := imul_nn (876446673/5000000000) (2071223847/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-39325447/125000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2842521661/10000000000) := imul_px (-39325447/125000000) (-2842521661/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1903747967/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (791345581/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3913007191/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5133404783/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp131 rp132 h1 h2
  have hx7r : (5096338680373418601/128000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (19945579027826091/500000000000000) := imul_nn (5096338680373418601/128000000000000000) (19945579027826091/500000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (277291/131072) (287317/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4411/2048) (5013/131072) (by norm_num) hx7
  have hc7r : (-5824692939/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5182102399/10000000000) := cos_encl2 _ (4411/2048) (isub (-5824692939/10000000000) (-5182102399/10000000000) (imul_py (-1101082191/2000000000) (-5501384383/10000000000) pt73.1 hd7.1 (by norm_num)) (imul_px (-4988781/156250000) (4988781/156250000) pt73.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (325256567/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8558641431/10000000000) := sin_encl2 _ (4411/2048) (iadd (325256567/400000000) (8558641431/10000000000) (imul_nn (333678999/400000000) (8348080631/10000000000) pt73.2 hd7.1 (by norm_num)) (imul_nx (-263201/12500000) (263201/12500000) pt73.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5824692939/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5182102399/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (325256567/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8558641431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1949420853/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1632032671/10000000000) := imul_px (-1949420853/10000000000) (-1632032671/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1280439151/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1432212329/5000000000) := imul_nn (1280439151/5000000000) (1432212329/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (-22836443/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1533349653/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6473885493/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (7997829441/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp133 rp134 h1 h2
  have hx8r : (5446057397657041719/128000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (85257103208909807/2000000000000000) := imul_nn (5446057397657041719/128000000000000000) (85257103208909807/2000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (5083387/1048576) (5168901/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2503/512) (42757/1048576) (by norm_num) hx8
  have hc8r : (1350811817/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1077578059/5000000000) := cos_encl2 _ (2503/512) (isub (1350811817/10000000000) (1077578059/5000000000) (imul_nn (1752254991/10000000000) (109607059/625000000) pt74.1 hd8.1 (by norm_num)) (imul_nx (-200721587/5000000000) (200721587/5000000000) pt74.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4958266753/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1220666143/1250000000) := sin_encl2 _ (2503/512) (iadd (-4958266753/5000000000) (-1220666143/1250000000) (imul_py (-9845023663/10000000000) (-9836838987/10000000000) pt74.2 hd8.1 (by norm_num)) (imul_px (-71509843/10000000000) (71509843/10000000000) pt74.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1350811817/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (1077578059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4958266753/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1220666143/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (196496547/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (669099727/10000000000) := imul_nn (196496547/5000000000) (669099727/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-3078732813/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1420518711/5000000000) := imul_px (-3078732813/10000000000) (-1420518711/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (21707513/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (110122469/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (84878817/250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5156792019/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp135 rp136 h1 h2
  have hx9r : (1438632792010277199/32000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (90086207670821551/2000000000000000) := imul_nn (1438632792010277199/32000000000000000) (90086207670821551/2000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1022333/1048576) (1112707/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2085/2048) (45187/1048576) (by norm_num) hx9
  have hc9r : (4878483179/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808446979/5000000000) := cos_encl2 _ (2085/2048) (isub (4878483179/10000000000) (2808446979/5000000000) (imul_nn (5245251111/10000000000) (2625063013/5000000000) pt75.1 hd9.1 (by norm_num)) (imul_px (-91691983/2500000000) (91691983/2500000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (517299661/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1092148973/1250000000) := sin_encl2 _ (2085/2048) (iadd (517299661/625000000) (1092148973/1250000000) (imul_nn (4251520917/5000000000) (4255472263/5000000000) pt75.2 hd9.1 (by norm_num)) (imul_px (-113123629/5000000000) (113123629/5000000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4878483179/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2808446979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (517299661/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1092148973/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (52937453/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1632055797/10000000000) := imul_nn (52937453/400000000) (1632055797/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1122665611/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2538695693/10000000000) := imul_nn (1122665611/5000000000) (2538695693/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1670756533/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3834505177/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2820241951/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (240483991/312500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp137 rp138 h1 h2
  have hx10r : (603047035854895509/12800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (47202994406396229/1000000000000000) := imul_nn (603047035854895509/12800000000000000) (47202994406396229/1000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (1641413/524288) (1688635/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (813/256) (23611/524288) (by norm_num) hx10
  have hc10r : (-5004774951/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9968628071/10000000000) := cos_encl2 _ (813/256) (isub (-5004774951/5000000000) (-9968628071/10000000000) (imul_py (-9994156269/10000000000) (-1248002713/1250000000) pt76.1 hd10.1 (by norm_num)) (imul_nx (-15393633/10000000000) (15393633/10000000000) pt76.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-791900283/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (54304087/5000000000) := sin_encl2 _ (813/256) (iadd (-791900283/10000000000) (54304087/5000000000) (imul_py (-170909683/5000000000) (-341472743/10000000000) pt76.2 hd10.1 (by norm_num)) (imul_nx (-450080917/10000000000) (450080917/10000000000) pt76.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-5004774951/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9968628071/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-791900283/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (54304087/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-2741036129/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-508060153/2000000000) := imul_px (-2741036129/10000000000) (-508060153/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (-108427817/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (29741491/10000000000) := imul_px (-108427817/5000000000) (29741491/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-267569899/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (323551103/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1355907067/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7725229203/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp139 rp140 h1 h2
  have hx11r : (3140043859728239823/64000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (98313706184769783/2000000000000000) := imul_nn (3140043859728239823/64000000000000000) (98313706184769783/2000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (1331923/262144) (1356589/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (5251/1024) (12333/262144) (by norm_num) hx11
  have hc11r : (3601950209/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4467275863/10000000000) := cos_encl2 _ (5251/1024) (isub (3601950209/10000000000) (4467275863/10000000000) (imul_nn (2016189629/5000000000) (2018423407/5000000000) pt77.1 hd11.1 (by norm_num)) (imul_nx (-430429049/10000000000) (430429049/10000000000) pt77.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-9338901957/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8948936499/10000000000) := sin_encl2 _ (5251/1024) (iadd (-9338901957/10000000000) (-8948936499/10000000000) (imul_py (-9148981791/10000000000) (-1827771333/2000000000) pt77.2 hd11.1 (by norm_num)) (imul_px (-94960083/5000000000) (94960083/5000000000) pt77.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (3601950209/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (4467275863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-9338901957/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8948936499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (433691163/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (144933803/1250000000) := imul_nn (433691163/5000000000) (144933803/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (-2423888951/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-269373149/1250000000) := imul_px (-2423888951/10000000000) (-269373149/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (-20289727/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (613418709/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2999739317/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (5570244011/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp141 rp142 h1 h2
  have hx12r : (6507970515792317997/128000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (101881172641344613/2000000000000000) := imul_nn (6507970515792317997/128000000000000000) (101881172641344613/2000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (605883/1048576) (707909/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1283/2048) (51013/1048576) (by norm_num) hx12
  have hc12r : (3903119369/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4193138971/5000000000) := cos_encl2 _ (1283/2048) (isub (3903119369/5000000000) (4193138971/5000000000) (imul_nn (8091464943/10000000000) (8101051737/10000000000) pt78.1 hd12.1 (by norm_num)) (imul_px (-57045241/2000000000) (57045241/2000000000) pt78.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (5461793243/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (78212003/125000000) := sin_encl2 _ (1283/2048) (iadd (5461793243/10000000000) (78212003/125000000) (imul_nn (1463976923/2500000000) (5862845791/10000000000) pt78.2 hd12.1 (by norm_num)) (imul_px (-394114449/10000000000) (394114449/10000000000) pt78.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (3903119369/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (4193138971/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (5461793243/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (78212003/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (446290607/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (1036334813/5000000000) := imul_nn (446290607/2500000000) (1036334813/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (249805019/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (773204247/5000000000) := imul_nn (249805019/2000000000) (773204247/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (791132579/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2263172231/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1062191103/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1423330501/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp143 rp144 h1 h2
  have hx13r : (6717602367189308781/128000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (10516292365595963/200000000000000) := imul_nn (6717602367189308781/128000000000000000) (10516292365595963/200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (1161707/524288) (1214485/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4641/2048) (26389/524288) (by norm_num) hx13
  have hc13r : (-6792770921/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60116911/100000000) := cos_encl2 _ (4641/2048) (isub (-6792770921/10000000000) (-60116911/100000000) (imul_py (-1281257691/2000000000) (-3199086783/5000000000) pt79.1 hd13.1 (by norm_num)) (imul_px (-193241233/5000000000) (193241233/5000000000) pt79.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (367316631/500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (8000954767/10000000000) := sin_encl2 _ (4641/2048) (iadd (367316631/500000000) (8000954767/10000000000) (imul_nn (1533756097/2000000000) (3839253451/5000000000) pt79.2 hd13.1 (by norm_num)) (imul_nx (-64489573/2000000000) (64489573/2000000000) pt79.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6792770921/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-60116911/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (367316631/500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (8000954767/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-802461397/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1310969301/10000000000) := imul_px (-802461397/5000000000) (-1310969301/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (801007269/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1890379467/10000000000) := imul_nn (801007269/5000000000) (1890379467/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-5664409/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (3215375161/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (117015579/200000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2251757993/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp145 rp146 h1 h2
  have hx14r : (86396139328248801/1600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (13525168814282779/250000000000000) := imul_nn (86396139328248801/1600000000000000) (13525168814282779/250000000000000) hT hL14 (by norm_num)
  have hx14 := ared 8 (3913389/1048576) (4021587/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (7749/2048) (54099/1048576) (by norm_num) hx14
  have hc14r : (-8317384113/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3844384977/5000000000) := cos_encl2 _ (7749/2048) (isub (-8317384113/10000000000) (-3844384977/5000000000) (imul_py (-2002101567/2500000000) (-7997747799/10000000000) pt80.1 hd14.1 (by norm_num)) (imul_nx (-61795569/2000000000) (61795569/2000000000) pt80.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-6401951573/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1113525683/2000000000) := sin_encl2 _ (7749/2048) (iadd (-6401951573/10000000000) (-1113525683/2000000000) (imul_py (-1197755051/2000000000) (-5980804733/10000000000) pt80.2 hd14.1 (by norm_num)) (imul_nx (-206588159/5000000000) (206588159/5000000000) pt80.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-8317384113/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3844384977/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-6401951573/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1113525683/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-376981511/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1604512021/10000000000) := imul_px (-376981511/2000000000) (-1604512021/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-725413587/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1161866823/10000000000) := imul_px (-725413587/5000000000) (-1161866823/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1907565191/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (80543157/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (137498493/312500000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (7845165149/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-44047039/625000000) (208639943/2500000000) hM hS14 (by norm_num)
  have e2 := imul_nn (90027138291/10000000000) (32165177111/2000000000) hT hI14 (by norm_num)
  have e3 := icmul (-2638870577/1000000000) (-11231584147/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (62933679897/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (139197277033/10000000000) := iadd (62933679897/10000000000) (139197277033/10000000000) (iadd (89322385667/10000000000) (161660445327/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2444067901/625000000) (3302269437/1000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-3432259753/10000000000) (-1787480409/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-5077895109/2500000000) (-8133067761/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (-4210294097/2000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (56766534559/10000000000) := isub (-4210294097/2000000000) (56766534559/10000000000) (isub (-37317606007/10000000000) (36454954123/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (40739563/625000000) (51540441/625000000) hM hr14 (by norm_num)
  have u2 := imul_px (-29741957067/10000000000) (-742902639/312500000) hT hi14 (by norm_num)
  have hY := iadd (-29090124059/10000000000) (-1434264837/625000000) u1 u2 (by norm_num)
  have v1 := imul_px (-19320302439/5000000000) (-32829820179/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (118002099/2500000000) (634736889/10000000000) hM hi14 (by norm_num)
  have hYI := isub (-39275341767/10000000000) (-1332073143/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-215301/512) (-4188784790039/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2619/1024) (123/32) hT h2s (by norm_num)
  have g1 := imul_nx (672095554899/10000000000) (396311017089/5000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-5576616951/10000000000) (-742902639/2500000000) hwi hi14 (by norm_num)
  have hZ := iadd (166629734487/2500000000) (394825211811/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1449022683/2000000000) (-2051863761/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (486681007623/10000000000) (305043497451/5000000000) hw hi14 (by norm_num)
  have hZI := isub (-617332108317/10000000000) (-98156947029/2000000000) g3 g4 (by norm_num)
  have hPR2 : (78375173223/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (39610659801/2500000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-8075152081/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (36741433867/5000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (78375173223/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 14 σ t (9/16) (19/32) (41/2) (3802097/16777216) (78375173223/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (2619/128) ≤ t) (h4 : t ≤ (41/2)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2619/128) ≤ t ∧ t ≤ (41/2) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp147 rp148 h1 h2
  have hx2r : (907676232942028833/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (14209517201497097/1000000000000000) := imul_nn (907676232942028833/64000000000000000) (14209517201497097/1000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1694121/1048576) (1722967/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3337/2048) (14423/1048576) (by norm_num) hx2
  have hc2r : (-722959111/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-448278987/10000000000) := cos_encl2 _ (3337/2048) (isub (-722959111/10000000000) (-448278987/10000000000) (imul_py (-2342587/40000000) (-146397837/2500000000) pt68.1 hd2.1 (by norm_num)) (imul_px (-137312361/10000000000) (137312361/10000000000) pt68.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9973836327/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4995445823/5000000000) := sin_encl2 _ (3337/2048) (iadd (9973836327/10000000000) (4995445823/5000000000) (imul_nn (311934119/312500000) (1996567233/2000000000) pt68.2 hd2.1 (by norm_num)) (imul_nx (-8055481/10000000000) (8055481/10000000000) pt68.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-722959111/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-448278987/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9973836327/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4995445823/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-119761513/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-290672889/10000000000) := imul_px (-119761513/2500000000) (-290672889/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (6467231147/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (331007461/500000000) := imul_nn (6467231147/10000000000) (331007461/500000000) hp2 hs2 (by norm_num)
  have hS2 : (2380238487/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (9709327111/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (6467231147/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (331007461/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp149 rp150 h1 h2
  have hx3r : (1438632792009669591/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (45043103835428959/2000000000000000) := imul_nn (1438632792009669591/64000000000000000) (45043103835428959/2000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3805053/1048576) (3850371/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1869/512) (22659/1048576) (by norm_num) hx3
  have hc3r : (-8838571747/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1078250349/1250000000) := cos_encl2 _ (1869/512) (isub (-8838571747/10000000000) (-1078250349/1250000000) (imul_py (-8733306801/10000000000) (-4365633869/5000000000) pt69.1 hd3.1 (by norm_num)) (imul_nx (-52632473/5000000000) (52632473/5000000000) pt69.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-5059999009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1170355063/2500000000) := sin_encl2 _ (1869/512) (iadd (-5059999009/10000000000) (-1170355063/2500000000) (imul_py (-4871278307/10000000000) (-2435070477/5000000000) pt69.2 hd3.1 (by norm_num)) (imul_nx (-94360351/5000000000) (94360351/5000000000) pt69.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8838571747/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1078250349/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-5059999009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1170355063/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4603535349/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-542648579/1250000000) := imul_px (-4603535349/10000000000) (-542648579/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (-2635480593/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-589001907/2500000000) := imul_px (-2635480593/10000000000) (-589001907/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (4917418599/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5368138479/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1915875277/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (533017699/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp151 rp152 h1 h2
  have hx4r : (1815352465885275501/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (2841903440297599/100000000000000) := imul_nn (1815352465885275501/64000000000000000) (2841903440297599/100000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1694571/524288) (1723029/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (6675/2048) (14229/524288) (by norm_num) hx4
  have hc4r : (-9962697011/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2473827141/2500000000) := cos_encl2 _ (6675/2048) (isub (-9962697011/10000000000) (-2473827141/2500000000) (imul_py (-1986166291/2000000000) (-248179353/250000000) pt70.1 hd4.1 (by norm_num)) (imul_nx (-7966389/2500000000) (7966389/2500000000) pt70.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-288730343/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-904180451/10000000000) := sin_encl2 _ (6675/2048) (iadd (-288730343/2000000000) (-904180451/10000000000) (imul_py (-1174132289/10000000000) (-1173699877/10000000000) pt70.2 hd4.1 (by norm_num)) (imul_nx (-134759713/5000000000) (134759713/5000000000) pt70.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-9962697011/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2473827141/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-288730343/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-904180451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-874850709/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-520057917/1250000000) := imul_px (-874850709/2000000000) (-520057917/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-63385433/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-9504023/250000000) := imul_px (-63385433/1000000000) (-9504023/250000000) hp4 hs4 (by norm_num)
  have hS4 : (271582527/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1207675143/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (99934257/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (30343599/78125000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp153 rp154 h1 h2
  have hx5r : (4215117892662464373/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (6598695440983459/200000000000000) := imul_nn (4215117892662464373/128000000000000000) (6598695440983459/200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1587795/1048576) (1654189/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1583/1024) (33197/1048576) (by norm_num) hx5
  have hc5r : (-33832367/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (56544631/1000000000) := cos_encl2 _ (1583/1024) (isub (-33832367/5000000000) (56544631/1000000000) (imul_nn (124414203/5000000000) (24895317/1000000000) pt71.1 hd5.1 (by norm_num)) (imul_px (-15824657/500000000) (15824657/500000000) pt71.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (4992004523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2501195569/2500000000) := sin_encl2 _ (1583/1024) (iadd (4992004523/5000000000) (2501195569/2500000000) (imul_nn (4995945343/5000000000) (2499225159/2500000000) pt71.2 hd5.1 (by norm_num)) (imul_px (-197041/250000000) (197041/250000000) pt71.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-33832367/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (56544631/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (4992004523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2501195569/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-5204501/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (27182419/1250000000) := imul_px (-5204501/2000000000) (27182419/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (1825654341/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (384763933/1000000000) := imul_nn (1825654341/5000000000) (384763933/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (517142549/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (285026899/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3424602453/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3865810001/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp155 rp156 h1 h2
  have hx6r : (4692618049905829899/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (14692427647677349/400000000000000) := imul_nn (4692618049905829899/128000000000000000) (14692427647677349/400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (171873/32768) (174175/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (5407/1024) (1151/32768) (by norm_num) hx6
  have hc6r : (5079055383/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (354663867/625000000) := cos_encl2 _ (5407/1024) (isub (5079055383/10000000000) (354663867/625000000) (imul_nn (2687589803/5000000000) (5378497649/10000000000) pt72.1 hd6.1 (by norm_num)) (imul_nx (-296124223/10000000000) (296124223/10000000000) pt72.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8619330721/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8236282589/10000000000) := sin_encl2 _ (5407/1024) (iadd (-8619330721/10000000000) (-8236282589/10000000000) (imul_py (-8430407051/10000000000) (-8425206259/10000000000) pt72.2 hd6.1 (by norm_num)) (imul_px (-18892367/1000000000) (18892367/1000000000) pt72.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (5079055383/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (354663867/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8619330721/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8236282589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (828720757/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (244804761/1250000000) := imul_nn (828720757/5000000000) (244804761/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-1487361269/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2687735347/10000000000) := imul_px (-1487361269/5000000000) (-2687735347/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2174584063/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3383572583/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (60538787/156250000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1008776931/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp157 rp158 h1 h2
  have hx7r : (5096338680373418601/128000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (19945579027826091/500000000000000) := imul_nn (5096338680373418601/128000000000000000) (19945579027826091/500000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (277291/131072) (287317/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4411/2048) (5013/131072) (by norm_num) hx7
  have hc7r : (-5824692939/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5182102399/10000000000) := cos_encl2 _ (4411/2048) (isub (-5824692939/10000000000) (-5182102399/10000000000) (imul_py (-1101082191/2000000000) (-5501384383/10000000000) pt73.1 hd7.1 (by norm_num)) (imul_px (-4988781/156250000) (4988781/156250000) pt73.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (325256567/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8558641431/10000000000) := sin_encl2 _ (4411/2048) (iadd (325256567/400000000) (8558641431/10000000000) (imul_nn (333678999/400000000) (8348080631/10000000000) pt73.2 hd7.1 (by norm_num)) (imul_nx (-263201/12500000) (263201/12500000) pt73.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5824692939/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5182102399/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (325256567/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8558641431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1834409559/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1535746327/10000000000) := imul_px (-1834409559/10000000000) (-1535746327/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2409792107/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (673857567/2500000000) := imul_nn (2409792107/10000000000) (673857567/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (42521813/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (115489141/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (251370979/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (7739314923/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp159 rp160 h1 h2
  have hx8r : (5446057397657041719/128000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (85257103208909807/2000000000000000) := imul_nn (5446057397657041719/128000000000000000) (85257103208909807/2000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (5083387/1048576) (5168901/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2503/512) (42757/1048576) (by norm_num) hx8
  have hc8r : (1350811817/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1077578059/5000000000) := cos_encl2 _ (2503/512) (isub (1350811817/10000000000) (1077578059/5000000000) (imul_nn (1752254991/10000000000) (109607059/625000000) pt74.1 hd8.1 (by norm_num)) (imul_nx (-200721587/5000000000) (200721587/5000000000) pt74.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4958266753/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1220666143/1250000000) := sin_encl2 _ (2503/512) (iadd (-4958266753/5000000000) (-1220666143/1250000000) (imul_py (-9845023663/10000000000) (-9836838987/10000000000) pt74.2 hd8.1 (by norm_num)) (imul_px (-71509843/10000000000) (71509843/10000000000) pt74.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1350811817/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (1077578059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4958266753/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1220666143/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (73653489/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (627002467/10000000000) := imul_nn (73653489/2000000000) (627002467/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1442515211/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2662290021/10000000000) := imul_px (-1442515211/5000000000) (-2662290021/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (708441949/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2474828723/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3399244053/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2538512451/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp161 rp162 h1 h2
  have hx9r : (1438632792010277199/32000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (90086207670821551/2000000000000000) := imul_nn (1438632792010277199/32000000000000000) (90086207670821551/2000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1022333/1048576) (1112707/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2085/2048) (45187/1048576) (by norm_num) hx9
  have hc9r : (4878483179/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808446979/5000000000) := cos_encl2 _ (2085/2048) (isub (4878483179/10000000000) (2808446979/5000000000) (imul_nn (5245251111/10000000000) (2625063013/5000000000) pt75.1 hd9.1 (by norm_num)) (imul_px (-91691983/2500000000) (91691983/2500000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (517299661/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1092148973/1250000000) := sin_encl2 _ (2085/2048) (iadd (517299661/625000000) (1092148973/1250000000) (imul_nn (4251520917/5000000000) (4255472263/5000000000) pt75.2 hd9.1 (by norm_num)) (imul_px (-113123629/5000000000) (113123629/5000000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4878483179/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2808446979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (517299661/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1092148973/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1235614581/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1523754289/10000000000) := imul_nn (1235614581/10000000000) (1523754289/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2096333571/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1185115257/5000000000) := imul_nn (2096333571/10000000000) (1185115257/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (194405653/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (999645753/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (686947203/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (930906927/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp163 rp164 h1 h2
  have hx10r : (603047035854895509/12800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (47202994406396229/1000000000000000) := imul_nn (603047035854895509/12800000000000000) (47202994406396229/1000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (1641413/524288) (1688635/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (813/256) (23611/524288) (by norm_num) hx10
  have hc10r : (-5004774951/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9968628071/10000000000) := cos_encl2 _ (813/256) (isub (-5004774951/5000000000) (-9968628071/10000000000) (imul_py (-9994156269/10000000000) (-1248002713/1250000000) pt76.1 hd10.1 (by norm_num)) (imul_nx (-15393633/10000000000) (15393633/10000000000) pt76.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-791900283/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (54304087/5000000000) := sin_encl2 _ (813/256) (iadd (-791900283/10000000000) (54304087/5000000000) (imul_py (-170909683/5000000000) (-341472743/10000000000) pt76.2 hd10.1 (by norm_num)) (imul_nx (-450080917/10000000000) (450080917/10000000000) pt76.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-5004774951/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9968628071/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-791900283/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (54304087/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-7971037/31250000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2363932533/10000000000) := imul_px (-7971037/31250000) (-2363932533/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-20179981/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (13838301/5000000000) := imul_px (-20179981/1000000000) (13838301/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (-60667531/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1634650479/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (2646888907/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3737466009/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp165 rp166 h1 h2
  have hx11r : (3140043859728239823/64000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (98313706184769783/2000000000000000) := imul_nn (3140043859728239823/64000000000000000) (98313706184769783/2000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (1331923/262144) (1356589/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (5251/1024) (12333/262144) (by norm_num) hx11
  have hc11r : (3601950209/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4467275863/10000000000) := cos_encl2 _ (5251/1024) (isub (3601950209/10000000000) (4467275863/10000000000) (imul_nn (2016189629/5000000000) (2018423407/5000000000) pt77.1 hd11.1 (by norm_num)) (imul_nx (-430429049/10000000000) (430429049/10000000000) pt77.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-9338901957/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8948936499/10000000000) := sin_encl2 _ (5251/1024) (iadd (-9338901957/10000000000) (-8948936499/10000000000) (imul_py (-9148981791/10000000000) (-1827771333/2000000000) pt77.2 hd11.1 (by norm_num)) (imul_px (-94960083/5000000000) (94960083/5000000000) pt77.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (3601950209/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (4467275863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-9338901957/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8948936499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (100595139/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (67235121/625000000) := imul_nn (100595139/1250000000) (67235121/625000000) hp11 hc11 (by norm_num)
  have hi11 : (-2811119/12500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-1999404677/10000000000) := imul_px (-2811119/12500000) (-1999404677/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (99042901/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (542082483/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1522441307/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (5475527341/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp167 rp168 h1 h2
  have hx12r : (6507970515792317997/128000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (101881172641344613/2000000000000000) := imul_nn (6507970515792317997/128000000000000000) (101881172641344613/2000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (605883/1048576) (707909/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1283/2048) (51013/1048576) (by norm_num) hx12
  have hc12r : (3903119369/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4193138971/5000000000) := cos_encl2 _ (1283/2048) (isub (3903119369/5000000000) (4193138971/5000000000) (imul_nn (8091464943/10000000000) (8101051737/10000000000) pt78.1 hd12.1 (by norm_num)) (imul_px (-57045241/2000000000) (57045241/2000000000) pt78.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (5461793243/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (78212003/125000000) := sin_encl2 _ (1283/2048) (iadd (5461793243/10000000000) (78212003/125000000) (imul_nn (1463976923/2500000000) (5862845791/10000000000) pt78.2 hd12.1 (by norm_num)) (imul_px (-394114449/10000000000) (394114449/10000000000) pt78.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (3903119369/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (4193138971/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (5461793243/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (78212003/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (13214271/80000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (1917810653/10000000000) := imul_nn (13214271/80000000) (1917810653/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (577852043/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (286173797/2000000000) := imul_nn (577852043/5000000000) (286173797/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (1849869677/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1157055767/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (42005867/100000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3453198163/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp169 rp170 h1 h2
  have hx13r : (6717602367189308781/128000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (10516292365595963/200000000000000) := imul_nn (6717602367189308781/128000000000000000) (10516292365595963/200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (1161707/524288) (1214485/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4641/2048) (26389/524288) (by norm_num) hx13
  have hc13r : (-6792770921/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60116911/100000000) := cos_encl2 _ (4641/2048) (isub (-6792770921/10000000000) (-60116911/100000000) (imul_py (-1281257691/2000000000) (-3199086783/5000000000) pt79.1 hd13.1 (by norm_num)) (imul_px (-193241233/5000000000) (193241233/5000000000) pt79.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (367316631/500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (8000954767/10000000000) := sin_encl2 _ (4641/2048) (iadd (367316631/500000000) (8000954767/10000000000) (imul_nn (1533756097/2000000000) (3839253451/5000000000) pt79.2 hd13.1 (by norm_num)) (imul_nx (-64489573/2000000000) (64489573/2000000000) pt79.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6792770921/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-60116911/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (367316631/500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (8000954767/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-74065069/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-604994907/5000000000) := imul_px (-74065069/500000000) (-604994907/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (147861683/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (436192589/2500000000) := imul_nn (147861683/1000000000) (436192589/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (368568297/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1709116627/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (567920353/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4325583341/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-69432863/500000000) (-138213111/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (116201828477/10000000000) (177348916981/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-962845897/500000000) (-7864933791/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (95556253277/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (2523138067/156250000) := iadd (95556253277/10000000000) (2523138067/156250000) (iadd (114813171217/10000000000) (17721070387/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7541252889/10000000000) (70073781707/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-702907293/2000000000) (-2129701323/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (1922201879/1000000000) (5670503657/2500000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-203297819/156250000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (27183149691/5000000000) := isub (-203297819/156250000) (27183149691/5000000000) (isub (2417738553/2500000000) (18397079543/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (22687309/500000000) (300889343/5000000000) hM hr13 (by norm_num)
  have u2 := imul_nn (6050777309/2000000000) (17883896149/5000000000) hT hi13 (by norm_num)
  have hY := iadd (1228305309/400000000) (4546196373/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3036667829/1000000000) (-24757525959/10000000000) hT hr13 (by norm_num)
  have v2 := imul_py (-354406479/5000000000) (-554481311/10000000000) hM hi13 (by norm_num)
  have hYI := isub (-29812196979/10000000000) (-24048713001/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-107649/256) (-4188726196289/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (9591064453/2500000000) (41/8) hT h2s (by norm_num)
  have g1 := imul_nx (253415801557/5000000000) (38930813539/625000000) hw hr13 (by norm_num)
  have g2 := imul_nn (5672603727/10000000000) (357677923/400000000) hwi hi13 (by norm_num)
  have hZ := iadd (512504206841/10000000000) (631834964699/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-7591669573/10000000000) (-4642036117/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_py (-2865948243/39062500) (-619352105009/10000000000) hw hi13 (by norm_num)
  have hZI := isub (152940108859/2500000000) (729040714091/10000000000) g3 g4 (by norm_num)
  have hPR2 : (40328375581/5000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (150177244059/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (366854667/1250000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (73945735783/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (40328375581/5000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (366854667/1250000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (19/32) (5/8) (41/2) (914653/4194304) (40328375581/5000000000) (366854667/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (651/32) ≤ t) (h4 : t ≤ (1307/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (651/32) ≤ t ∧ t ≤ (1307/64) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp172 rp173 h1 h2
  have hx2r : (225619407271959057/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (452971682496505019/32000000000000000) := imul_nn (225619407271959057/16000000000000000) (452971682496505019/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1609397/1048576) (1666379/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3199/2048) (28491/1048576) (by norm_num) hx2
  have hc2r : (-183888343/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (359545817/10000000000) := cos_encl2 _ (3199/2048) (isub (-183888343/10000000000) (359545817/10000000000) (imul_nn (87812523/10000000000) (87844951/10000000000) pt171.1 hd2.1 (by norm_num)) (imul_px (-135850433/5000000000) (135850433/5000000000) pt171.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (312298003/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500500251/2500000000) := sin_encl2 _ (3199/2048) (iadd (312298003/312500000) (2500500251/2500000000) (imul_nn (19523287/19531250) (2499903539/2500000000) pt171.2 hd2.1 (by norm_num)) (imul_px (-74589/312500000) (74589/312500000) pt171.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-183888343/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (359545817/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (312298003/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2500500251/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-23847373/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (233136669/10000000000) := imul_px (-23847373/2000000000) (233136669/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (6205274019/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3242748329/5000000000) := imul_nn (6205274019/10000000000) (3242748329/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1976152627/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (10233136669/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (6205274019/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3242748329/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp175 rp176 h1 h2
  have hx3r : (357598299961166439/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1435886261290381693/64000000000000000) := imul_nn (357598299961166439/16000000000000000) (1435886261290381693/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (114699/32768) (117525/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (7257/2048) (1413/32768) (by norm_num) hx3
  have hc3r : (-4685998149/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180522291/200000000) := cos_encl2 _ (7257/2048) (isub (-4685998149/5000000000) (-180522291/200000000) (imul_py (-9203333709/10000000000) (-9194777139/10000000000) pt174.1 hd3.1 (by norm_num)) (imul_nx (-168662589/10000000000) (168662589/10000000000) pt174.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1077052191/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1755426079/5000000000) := sin_encl2 _ (7257/2048) (iadd (-1077052191/2500000000) (-1755426079/5000000000) (imul_py (-3911348701/10000000000) (-3907712221/10000000000) pt174.2 hd3.1 (by norm_num)) (imul_nx (-396860063/10000000000) (396860063/10000000000) pt174.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4685998149/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-180522291/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1077052191/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1755426079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2358312933/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-530139137/1250000000) := imul_px (-2358312933/5000000000) (-530139137/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (-271022953/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-12887883/78125000) := imul_px (-271022953/1250000000) (-12887883/78125000) hp3 hs3 (by norm_num)
  have hS3 : (5164137269/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5992023573/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (807418079/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2417923817/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp178 rp179 h1 h2
  have hx4r : (451238814544220829/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (90594336499242973/3200000000000000) := imul_nn (451238814544220829/16000000000000000) (90594336499242973/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1609397/524288) (1666379/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (3199/1024) (28491/524288) (by norm_num) hx4
  have hc4r : (-10008003673/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9974146499/10000000000) := cos_encl2 _ (3199/1024) (isub (-10008003673/10000000000) (-9974146499/10000000000) (imul_py (-9998456653/10000000000) (-9983693519/10000000000) pt177.1 hd4.1 (by norm_num)) (imul_px (-477351/500000000) (477351/500000000) pt177.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-45989389/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (719021953/10000000000) := sin_encl2 _ (3199/1024) (iadd (-45989389/1250000000) (719021953/10000000000) (imul_nn (87711859/5000000000) (175683123/10000000000) pt177.2 hd4.1 (by norm_num)) (imul_nx (-54333883/1000000000) (54333883/1000000000) pt177.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-10008003673/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9974146499/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-45989389/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (719021953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-105196219/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-3845557967/10000000000) := imul_px (-105196219/250000000) (-3845557967/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-154689307/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (302311603/10000000000) := imul_px (-154689307/10000000000) (302311603/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (956288509/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1073232803/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (60662517/156250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5138159237/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp181 rp182 h1 h2
  have hx5r : (1047744080993991717/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (210353535155253193/6400000000000000) := imul_nn (1047744080993991717/32000000000000000) (210353535155253193/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1390487/1048576) (1522793/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2845/2048) (66153/1048576) (by norm_num) hx5
  have hc5r : (591145029/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2426896473/10000000000) := cos_encl2 _ (2845/2048) (isub (591145029/5000000000) (2426896473/10000000000) (imul_nn (1802795839/10000000000) (451597673/2500000000) pt180.1 hd5.1 (by norm_num)) (imul_px (-620505781/10000000000) (620505781/10000000000) pt180.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9701958837/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4974728431/5000000000) := sin_encl2 _ (2845/2048) (iadd (9701958837/10000000000) (4974728431/5000000000) (imul_nn (9815921167/10000000000) (2458873633/2500000000) pt180.2 hd5.1 (by norm_num)) (imul_px (-11396233/1000000000) (11396233/1000000000) pt180.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (591145029/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2426896473/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9701958837/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4974728431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (391004721/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (110944353/1250000000) := imul_nn (391004721/10000000000) (110944353/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (3208613393/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3638675373/10000000000) := imul_nn (3208613393/10000000000) (3638675373/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (134729323/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (303402043/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7091014481/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (877683461/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp184 rp185 h1 h2
  have hx6r : (1166435414466855771/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (468365925256446223/12800000000000000) := imul_nn (1166435414466855771/32000000000000000) (468365925256446223/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (5279363/1048576) (5426557/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (10455/2048) (73597/1048576) (by norm_num) hx6
  have hc6r : (1583969591/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2237158873/5000000000) := cos_encl2 _ (10455/2048) (isub (1583969591/5000000000) (2237158873/5000000000) (imul_nn (3816416659/10000000000) (3825840269/10000000000) pt183.1 hd6.1 (by norm_num)) (imul_nx (-648477477/10000000000) (648477477/10000000000) pt183.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9507733441/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8947923057/10000000000) := sin_encl2 _ (10455/2048) (iadd (-9507733441/10000000000) (-8947923057/10000000000) (imul_py (-4619603507/5000000000) (-2304112371/2500000000) pt183.2 hd6.1 (by norm_num)) (imul_px (-268526427/10000000000) (268526427/10000000000) pt183.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1583969591/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2237158873/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9507733441/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8947923057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (115533431/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (365024901/2500000000) := imul_nn (115533431/1250000000) (365024901/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-3102649079/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2610616409/10000000000) := imul_px (-3102649079/10000000000) (-2610616409/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1135780339/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2247060017/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1994182701/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (6166218201/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp187 rp188 h1 h2
  have hx7r : (1266787507034400729/32000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (635826141204114657/16000000000000000) := imul_nn (1266787507034400729/32000000000000000) (635826141204114657/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1979401/1048576) (2139127/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2011/1024) (79863/1048576) (by norm_num) hx7
  have hc7r : (-4533817507/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-311561079/1000000000) := cos_encl2 _ (2011/1024) (isub (-4533817507/10000000000) (-311561079/1000000000) (imul_py (-76605377/200000000) (-3819159447/10000000000) pt186.1 hd7.1 (by norm_num)) (imul_px (-703548657/10000000000) (703548657/10000000000) pt186.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8918853773/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1905819567/2000000000) := sin_encl2 _ (2011/1024) (iadd (8918853773/10000000000) (1905819567/2000000000) (imul_nn (4605289829/5000000000) (184747439/200000000) pt186.2 hd7.1 (by norm_num)) (imul_nx (-58345177/2000000000) (58345177/2000000000) pt186.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4533817507/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-311561079/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8918853773/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1905819567/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1343624663/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-817594679/10000000000) := imul_px (-1343624663/10000000000) (-817594679/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2340474431/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2824006667/10000000000) := imul_nn (2340474431/10000000000) (2824006667/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (185587203/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (735305071/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6328839833/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2247556217/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp190 rp191 h1 h2
  have hx8r : (1353716443632964551/32000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2717830094976710189/64000000000000000) := imul_nn (1353716443632964551/32000000000000000) (2717830094976710189/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (4827751/1048576) (4998553/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2399/512) (85401/1048576) (by norm_num) hx8
  have hc8r : (-27063571/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (27332767/500000000) := cos_encl2 _ (2399/512) (isub (-27063571/250000000) (27332767/500000000) (imul_py (-268388823/10000000000) (-267498677/10000000000) pt189.1 hd8.1 (by norm_num)) (imul_nx (-814154017/10000000000) (814154017/10000000000) pt189.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5009128291/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9941384583/10000000000) := sin_encl2 _ (2399/512) (iadd (-5009128291/5000000000) (-9941384583/10000000000) (imul_py (-2499099431/2500000000) (-9963243441/10000000000) pt189.2 hd8.1 (by norm_num)) (imul_nx (-10929429/5000000000) (10929429/5000000000) pt189.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-27063571/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (27332767/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5009128291/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9941384583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-73782617/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (37258259/2500000000) := imul_px (-73782617/2500000000) (37258259/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-546249559/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2379974277/10000000000) := imul_px (-546249559/2000000000) (-2379974277/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (632805547/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3825558391/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1798796019/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6610250591/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp193 rp194 h1 h2
  have hx9r : (357598299961317471/8000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2871772522579604077/64000000000000000) := imul_nn (357598299961317471/8000000000000000) (2871772522579604077/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (376065/524288) (466175/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1645/2048) (45055/524288) (by norm_num) hx9
  have hc9r : (6299882421/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1512460701/2000000000) := cos_encl2 _ (1645/2048) (isub (6299882421/10000000000) (1512460701/2000000000) (imul_nn (6918272891/10000000000) (1388782607/2000000000) pt192.1 hd9.1 (by norm_num)) (imul_px (-61839047/1000000000) (61839047/1000000000) pt192.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (6572675923/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948176341/2500000000) := sin_encl2 _ (1645/2048) (iadd (6572675923/10000000000) (1948176341/2500000000) (imul_nn (1433881041/2000000000) (3597988041/5000000000) pt192.2 hd9.1 (by norm_num)) (imul_px (-298364641/5000000000) (298364641/5000000000) pt192.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6299882421/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1512460701/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (6572675923/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1948176341/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (695441251/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (957685323/5000000000) := imul_nn (695441251/5000000000) (957685323/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (362777403/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (246715817/1250000000) := imul_nn (362777403/2500000000) (246715817/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (2023688049/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5740929037/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (100974033/200000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (8583977127/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp196 rp197 h1 h2
  have hx10r : (149898289553851461/3200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1504739358272191983/32000000000000000) := imul_nn (149898289553851461/3200000000000000) (1504739358272191983/32000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (187469/65536) (199283/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (6043/2048) (5907/65536) (by norm_num) hx10
  have hc10r : (-1997870291/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9607409047/10000000000) := cos_encl2 _ (6043/2048) (isub (-1997870291/2000000000) (-9607409047/10000000000) (imul_py (-4909160727/5000000000) (-1222304881/1250000000) pt195.1 hd10.1 (by norm_num)) (imul_px (-171030001/10000000000) (171030001/10000000000) pt195.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (251211519/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (695619123/2500000000) := sin_encl2 _ (6043/2048) (iadd (251211519/2500000000) (695619123/2500000000) (imul_nn (1889807393/10000000000) (75900607/400000000) pt195.2 hd10.1 (by norm_num)) (imul_nx (-884961317/10000000000) (884961317/10000000000) pt195.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-1997870291/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9607409047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (251211519/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (695619123/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-592212449/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-986452089/5000000000) := imul_px (-592212449/2500000000) (-986452089/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (206347519/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (65982951/1000000000) := imul_nn (206347519/10000000000) (65982951/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (-345161747/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3768024859/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (5255049169/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (9243806637/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp199 rp200 h1 h2
  have hx11r : (780514911295564767/16000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (3134049121548636741/64000000000000000) := imul_nn (780514911295564767/16000000000000000) (3134049121548636741/64000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (2516519/524288) (2614745/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (5011/1024) (49113/524288) (by norm_num) hx11
  have hc11r : (174486483/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2723188743/10000000000) := cos_encl2 _ (5011/1024) (isub (174486483/2000000000) (2723188743/10000000000) (imul_nn (896928953/5000000000) (450440813/2500000000) pt198.1 hd11.1 (by norm_num)) (imul_nx (-921425491/10000000000) (921425491/10000000000) pt198.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-5002562281/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1924880891/2000000000) := sin_encl2 _ (5011/1024) (iadd (-5002562281/5000000000) (-1924880891/2000000000) (imul_py (-2459085821/2500000000) (-9793185733/10000000000) pt198.2 hd11.1 (by norm_num)) (imul_px (-84390639/5000000000) (84390639/5000000000) pt198.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (174486483/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2723188743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-5002562281/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1924880891/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (5243533/312500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (60842577/1000000000) := imul_nn (5243533/312500000) (60842577/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (-17883081/80000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-1851041083/10000000000) := imul_px (-17883081/80000000) (-1851041083/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-177368691/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4376450629/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (754916011/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3696382777/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp202 rp203 h1 h2
  have hx12r : (1617674229011378013/32000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3247772991274083151/64000000000000000) := imul_nn (1617674229011378013/32000000000000000) (3247772991274083151/64000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (150259/524288) (252173/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (393/1024) (50957/524288) (by norm_num) hx12
  have hc12r : (8864803919/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9636450567/10000000000) := cos_encl2 _ (393/1024) (isub (8864803919/10000000000) (9636450567/10000000000) (imul_nn (9228729169/10000000000) (9272525317/10000000000) pt201.1 hd12.1 (by norm_num)) (imul_px (-1455701/40000000) (1455701/40000000) pt201.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (2825457847/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (929117607/2000000000) := sin_encl2 _ (393/1024) (iadd (2825457847/10000000000) (929117607/2000000000) (imul_nn (745336043/2000000000) (3744365667/10000000000) pt201.2 hd12.1 (by norm_num)) (imul_px (-28163199/312500000) (28163199/312500000) pt201.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (8864803919/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (9636450567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (2825457847/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (929117607/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (200743587/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (2039055763/10000000000) := imul_nn (200743587/1250000000) (2039055763/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (127965051/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (245749537/2500000000) := imul_nn (127965051/2500000000) (245749537/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (285716001/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (801938299/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (441440531/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4187881851/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp205 rp206 h1 h2
  have hx13r : (1669782031706849949/32000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (335238881020339601/6400000000000000) := imul_nn (1669782031706849949/32000000000000000) (335238881020339601/6400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2008233/1048576) (2218839/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (129/64) (105303/1048576) (by norm_num) hx13
  have hc13r : (-5209551029/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3374815293/10000000000) := cos_encl2 _ (129/64) (isub (-5209551029/10000000000) (-3374815293/10000000000) (imul_py (-2151516163/5000000000) (-1070333499/2500000000) pt204.1 hd13.1 (by norm_num)) (imul_px (-906518703/10000000000) (906518703/10000000000) pt204.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (8549194529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9458975029/10000000000) := sin_encl2 _ (129/64) (iadd (8549194529/10000000000) (9458975029/10000000000) (imul_nn (4490662773/5000000000) (2256711003/2500000000) pt204.2 hd13.1 (by norm_num)) (imul_nx (-432131017/10000000000) (432131017/10000000000) pt204.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5209551029/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3374815293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (8549194529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (9458975029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1048542401/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-72330843/1250000000) := imul_px (-1048542401/10000000000) (-72330843/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (1465847209/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1903837073/10000000000) := imul_nn (1465847209/10000000000) (1903837073/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (95009401/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (22800233/39062500) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4997371457/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (411184031/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp208 rp209 h1 h2
  have hx14r : (21475329019736529/400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (431155991226038833/8000000000000000) := imul_nn (21475329019736529/400000000000000) (431155991226038833/8000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 8 (3588993/1048576) (3805311/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (7221/2048) (108159/1048576) (by norm_num) hx14
  have hc14r : (-301792611/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8834643373/10000000000) := cos_encl2 _ (7221/2048) (isub (-301792611/312500000) (-8834643373/10000000000) (imul_py (-927066251/1000000000) (-1844268883/2000000000) pt207.1 hd14.1 (by norm_num)) (imul_nx (-193350521/5000000000) (193350521/5000000000) pt207.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2352614989/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1386388519/5000000000) := sin_encl2 _ (7221/2048) (iadd (-2352614989/5000000000) (-1386388519/5000000000) (imul_py (-3748975413/10000000000) (-3729031603/10000000000) pt207.2 hd14.1 (by norm_num)) (imul_nx (-191250913/2000000000) (191250913/2000000000) pt207.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-301792611/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8834643373/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2352614989/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1386388519/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-463947541/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1439545977/10000000000) := imul_px (-463947541/2500000000) (-1439545977/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-452086093/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-9036109/200000000) := imul_px (-452086093/5000000000) (-9036109/200000000) hp14 hs14 (by norm_num)
  have hS14 : (-18446907/125000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (4397313671/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (4093199271/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (393111813/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-1648992627/10000000000) (55340721/1000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (83271022669/10000000000) (200702007653/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-3247632787/1250000000) (-10076821839/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (27820483873/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (36220354237/2000000000) := iadd (27820483873/5000000000) (36220354237/2000000000) (iadd (40811015021/5000000000) (201255414863/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3767204289/1250000000) (718411121/80000000) hT hS14 (by norm_num)
  have f2 := imul_py (-3685423247/10000000000) (-319781193/2500000000) hM hI14 (by norm_num)
  have f3 := icmul (-3164602651/2500000000) (-63252763/100000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (-563330831/250000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (13268152997/1250000000) := isub (-563330831/250000000) (13268152997/1250000000) (isub (-1442925477/500000000) (23371703343/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (449858117/10000000000) (21747541/312500000) hM hr14 (by norm_num)
  have u2 := imul_px (-18464891361/10000000000) (-9191417123/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-4503758311/2500000000) (-8495495811/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-9474678689/2500000000) (-29285763469/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (141189203/10000000000) (33906457/1000000000) hM hi14 (by norm_num)
  have hYI := isub (-19118889663/5000000000) (-919592271/312500000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4173107910157/10000000000) (-424001/1024) hm hsq (by norm_num)
  have hwi := imul_nn (651/128) (3921/512) hT h2s (by norm_num)
  have g1 := imul_nx (149015852977/2500000000) (387220630649/5000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-6924334261/10000000000) (-57446357/250000000) hwi hi14 (by norm_num)
  have hZ := iadd (589139077647/10000000000) (386071703509/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-7106009017/5000000000) (-7321440867/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (46769033839/2500000000) (75464162031/2000000000) hw hi14 (by norm_num)
  have hZI := isub (-391532828189/10000000000) (-194397576223/10000000000) g3 g4 (by norm_num)
  have hPR2 : (507163967/80000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (48676344879/2500000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-10150309453/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (12410698521/1000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (507163967/80000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 14 σ t (5/8) (11/16) (1307/64) (805991/4194304) (507163967/80000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

end RB2_GX_c6
end EM

#print axioms EM.RB2_GX_c6.tile0
#print axioms EM.RB2_GX_c6.tile1
#print axioms EM.RB2_GX_c6.tile2
#print axioms EM.RB2_GX_c6.tile3
#print axioms EM.RB2_GX_c6.tile4
#print axioms EM.RB2_GX_c6.tile5
#print axioms EM.RB2_GX_c6.tile6
#print axioms EM.RB2_GX_c6.tile7
