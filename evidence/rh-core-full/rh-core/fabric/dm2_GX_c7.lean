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
namespace RB2_GX_c7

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

theorem pt0 : ((1756899/200000000) ≤ Real.cos (3199/2048) ∧ Real.cos (3199/2048) ≤ (87844951/10000000000)) ∧ ((1999922831/2000000000) ≤ Real.sin (3199/2048) ∧ Real.sin (3199/2048) ≤ (2499903539/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 12 16 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 11 16 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-9203333709/10000000000) ≤ Real.cos (7257/2048) ∧ Real.cos (7257/2048) ≤ (-2300833427/2500000000)) ∧ ((-3911348701/10000000000) ≤ Real.sin (7257/2048) ∧ Real.sin (7257/2048) ≤ (-39113487/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 12 16 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 11 16 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-9998456653/10000000000) ≤ Real.cos (3199/1024) ∧ Real.cos (3199/1024) ≤ (-2499614163/2500000000)) ∧ ((87841561/5000000000) ≤ Real.sin (3199/1024) ∧ Real.sin (3199/1024) ≤ (175683123/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 12 16 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 11 16 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((1806390691/10000000000) ≤ Real.cos (2845/2048) ∧ Real.cos (2845/2048) ≤ (451597673/2500000000)) ∧ ((9835494531/10000000000) ≤ Real.sin (2845/2048) ∧ Real.sin (2845/2048) ≤ (2458873633/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 12 16 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 11 16 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((956460067/2500000000) ≤ Real.cos (10455/2048) ∧ Real.cos (10455/2048) ≤ (3825840269/10000000000)) ∧ ((-4619603507/5000000000) ≤ Real.sin (10455/2048) ∧ Real.sin (10455/2048) ≤ (-9239207013/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 12 16 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 11 16 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-76605377/200000000) ≤ Real.cos (2011/1024) ∧ Real.cos (2011/1024) ≤ (-3830268849/10000000000)) ∧ ((9237371949/10000000000) ≤ Real.sin (2011/1024) ∧ Real.sin (2011/1024) ≤ (184747439/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 12 16 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 11 16 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-268388823/10000000000) ≤ Real.cos (2399/512) ∧ Real.cos (2399/512) ≤ (-134194411/5000000000)) ∧ ((-2499099431/2500000000) ≤ Real.sin (2399/512) ∧ Real.sin (2399/512) ≤ (-9996397723/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 12 16 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 11 16 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((3471956517/5000000000) ≤ Real.cos (1645/2048) ∧ Real.cos (1645/2048) ≤ (1388782607/2000000000)) ∧ ((7195976081/10000000000) ≤ Real.sin (1645/2048) ∧ Real.sin (1645/2048) ≤ (3597988041/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 12 16 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 11 16 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-4909160727/5000000000) ≤ Real.cos (6043/2048) ∧ Real.cos (6043/2048) ≤ (-9818321453/10000000000)) ∧ ((948757587/5000000000) ≤ Real.sin (6043/2048) ∧ Real.sin (6043/2048) ≤ (75900607/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 12 16 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (1722623/8388608) :=
  rpow_hi 10 (by norm_num) (11/16) 11 16 (1722623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((1801763251/10000000000) ≤ Real.cos (5011/1024) ∧ Real.cos (5011/1024) ≤ (450440813/2500000000)) ∧ ((-2459085821/2500000000) ≤ Real.sin (5011/1024) ∧ Real.sin (5011/1024) ≤ (-9836343283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 11 (by norm_num) (3/4) 12 16 (1388817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3226731/16777216) :=
  rpow_hi 11 (by norm_num) (11/16) 11 16 (3226731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-158687027/5000000000) ≤ Real.cos (1641/1024) ∧ Real.cos (1641/1024) ≤ (-317374053/10000000000)) ∧ ((624685151/625000000) ≤ Real.sin (1641/1024) ∧ Real.sin (1641/1024) ≤ (9994962417/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 11 16 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 10 16 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4467247083/5000000000) ≤ Real.cos (1847/512) ∧ Real.cos (1847/512) ≤ (-1786898833/2000000000)) ∧ ((-561454779/1250000000) ≤ Real.sin (1847/512) ∧ Real.sin (1847/512) ≤ (-4491638231/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 11 16 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 10 16 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9979854743/10000000000) ≤ Real.cos (1641/512) ∧ Real.cos (1641/512) ≤ (-4989927371/5000000000)) ∧ ((-634428347/10000000000) ≤ Real.sin (1641/512) ∧ Real.sin (1641/512) ≤ (-317214173/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 11 16 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 10 16 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((174573337/2000000000) ≤ Real.cos (1519/1024) ∧ Real.cos (1519/1024) ≤ (436433343/5000000000)) ∧ ((2490458087/2500000000) ≤ Real.sin (1519/1024) ∧ Real.sin (1519/1024) ≤ (9961832349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 11 16 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 10 16 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((2386466597/5000000000) ≤ Real.cos (5335/1024) ∧ Real.cos (5335/1024) ≤ (954586639/2000000000)) ∧ ((-8787440397/10000000000) ≤ Real.sin (5335/1024) ∧ Real.sin (5335/1024) ≤ (-2196860099/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 11 16 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 10 16 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-4858441221/10000000000) ≤ Real.cos (133/64) ∧ Real.cos (133/64) ≤ (-242922061/500000000)) ∧ ((8740454731/10000000000) ≤ Real.sin (133/64) ∧ Real.sin (133/64) ≤ (2185113683/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 11 16 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 10 16 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((475421721/5000000000) ≤ Real.cos (4923/1024) ∧ Real.cos (4923/1024) ≤ (950843443/10000000000)) ∧ ((-4977346099/5000000000) ≤ Real.sin (4923/1024) ∧ Real.sin (4923/1024) ≤ (-9954692197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 11 16 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 10 16 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((5961260551/10000000000) ≤ Real.cos (1909/2048) ∧ Real.cos (1909/2048) ≤ (745157569/1250000000)) ∧ ((4014454279/5000000000) ≤ Real.sin (1909/2048) ∧ Real.sin (1909/2048) ≤ (8028908559/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 11 16 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 10 16 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-9984516517/10000000000) ≤ Real.cos (395/128) ∧ Real.cos (395/128) ≤ (-2496129129/2500000000)) ∧ ((556264261/10000000000) ≤ Real.sin (395/128) ∧ Real.sin (395/128) ≤ (278132131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 11 16 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 10 16 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((3162658579/10000000000) ≤ Real.cos (5155/1024) ∧ Real.cos (5155/1024) ≤ (158132929/500000000)) ∧ ((-9486705999/10000000000) ≤ Real.sin (5155/1024) ∧ Real.sin (5155/1024) ≤ (-4743352999/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (11/16) 11 16 (1613363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 10 16 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((8631623103/10000000000) ≤ Real.cos (271/512) ∧ Real.cos (271/512) ≤ (134869111/156250000)) ∧ ((100985311/200000000) ≤ Real.sin (271/512) ∧ Real.sin (271/512) ≤ (5049265551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (11/16) 11 16 (1519681/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 10 16 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-1400714941/2500000000) ≤ Real.cos (4435/2048) ∧ Real.cos (4435/2048) ≤ (-5602859763/10000000000)) ∧ ((4141496181/5000000000) ≤ Real.sin (4435/2048) ∧ Real.sin (4435/2048) ≤ (8282992363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (11/16) 11 16 (1438313/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((13:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1688401/8388608) :=
  rpow_hi 13 (by norm_num) (5/8) 10 16 (1688401/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-2342587/40000000) ≤ Real.cos (3337/2048) ∧ Real.cos (3337/2048) ≤ (-585646749/10000000000)) ∧ ((2495709041/2500000000) ≤ Real.sin (3337/2048) ∧ Real.sin (3337/2048) ≤ (1996567233/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-8733306801/10000000000) ≤ Real.cos (1869/512) ∧ Real.cos (1869/512) ≤ (-21833267/25000000)) ∧ ((-4871278307/10000000000) ≤ Real.sin (1869/512) ∧ Real.sin (1869/512) ≤ (-2435639153/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((-1986166291/2000000000) ≤ Real.cos (6675/2048) ∧ Real.cos (6675/2048) ≤ (-4965415727/5000000000)) ∧ ((-1174132289/10000000000) ≤ Real.sin (6675/2048) ∧ Real.sin (6675/2048) ≤ (-18345817/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((248953169/10000000000) ≤ Real.cos (1583/1024) ∧ Real.cos (1583/1024) ≤ (24895317/1000000000)) ∧ ((1999380127/2000000000) ≤ Real.sin (1583/1024) ∧ Real.sin (1583/1024) ≤ (2499225159/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((336156103/625000000) ≤ Real.cos (5407/1024) ∧ Real.cos (5407/1024) ≤ (5378497649/10000000000)) ∧ ((-8430407051/10000000000) ≤ Real.sin (5407/1024) ∧ Real.sin (5407/1024) ≤ (-168608141/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-1101082191/2000000000) ≤ Real.cos (4411/2048) ∧ Real.cos (4411/2048) ≤ (-2752705477/5000000000)) ∧ ((834808063/1000000000) ≤ Real.sin (4411/2048) ∧ Real.sin (4411/2048) ≤ (8348080631/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((1753712943/10000000000) ≤ Real.cos (2503/512) ∧ Real.cos (2503/512) ≤ (109607059/625000000)) ∧ ((-9845023663/10000000000) ≤ Real.sin (2503/512) ∧ Real.sin (2503/512) ≤ (-4922511831/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((210005041/400000000) ≤ Real.cos (2085/2048) ∧ Real.cos (2085/2048) ≤ (2625063013/5000000000)) ∧ ((340437781/400000000) ≤ Real.sin (2085/2048) ∧ Real.sin (2085/2048) ≤ (4255472263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-9994156269/10000000000) ≤ Real.cos (813/256) ∧ Real.cos (813/256) ≤ (-2498539067/2500000000)) ∧ ((-170909683/5000000000) ≤ Real.sin (813/256) ∧ Real.sin (813/256) ≤ (-68363873/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((4036846813/10000000000) ≤ Real.cos (5251/1024) ∧ Real.cos (5251/1024) ≤ (2018423407/5000000000)) ∧ ((-9148981791/10000000000) ≤ Real.sin (5251/1024) ∧ Real.sin (5251/1024) ≤ (-914898179/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((1012631467/1250000000) ≤ Real.cos (1283/2048) ∧ Real.cos (1283/2048) ≤ (8101051737/10000000000)) ∧ ((586284579/1000000000) ≤ Real.sin (1283/2048) ∧ Real.sin (1283/2048) ≤ (5862845791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-1281257691/2000000000) ≤ Real.cos (4641/2048) ∧ Real.cos (4641/2048) ≤ (-3203144227/5000000000)) ∧ ((7678506901/10000000000) ≤ Real.sin (4641/2048) ∧ Real.sin (4641/2048) ≤ (3839253451/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-2002101567/2500000000) ≤ Real.cos (7749/2048) ∧ Real.cos (7749/2048) ≤ (-8008406267/10000000000)) ∧ ((-1197755051/2000000000) ≤ Real.sin (7749/2048) ∧ Real.sin (7749/2048) ≤ (-2994387627/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (11/16) 11 16 (2733735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((14:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (805991/4194304) :=
  rpow_hi 14 (by norm_num) (5/8) 10 16 (805991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((2328335863/5000000000) ≤ Real.cos (10643/2048) ∧ Real.cos (10643/2048) ≤ (4656671727/10000000000)) ∧ ((-4424799669/5000000000) ≤ Real.sin (10643/2048) ∧ Real.sin (10643/2048) ≤ (-8849599337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (1303547/8388608) ≤ (((15:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (11/16) 11 16 (1303547/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((15:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (771975/4194304) :=
  rpow_hi 15 (by norm_num) (5/8) 10 16 (771975/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-113497503/2500000000) ≤ Real.cos (1655/1024) ∧ Real.cos (1655/1024) ≤ (-453990011/10000000000)) ∧ ((9989689337/10000000000) ≤ Real.sin (1655/1024) ∧ Real.sin (1655/1024) ≤ (4994844669/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((-2208984911/2500000000) ≤ Real.cos (929/256) ∧ Real.cos (929/256) ≤ (-8835939643/10000000000)) ∧ ((-4682538907/10000000000) ≤ Real.sin (929/256) ∧ Real.sin (929/256) ≤ (-2341269453/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-62245127/62500000) ≤ Real.cos (6619/2048) ∧ Real.cos (6619/2048) ≤ (-9959220319/10000000000)) ∧ ((-902181043/10000000000) ≤ Real.sin (6619/2048) ∧ Real.sin (6619/2048) ≤ (-451090521/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((561183921/10000000000) ≤ Real.cos (1551/1024) ∧ Real.cos (1551/1024) ≤ (280591961/5000000000)) ∧ ((9984241213/10000000000) ≤ Real.sin (1551/1024) ∧ Real.sin (1551/1024) ≤ (4992120607/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((5078853733/10000000000) ≤ Real.cos (5371/1024) ∧ Real.cos (5371/1024) ≤ (2539426867/5000000000)) ∧ ((-1076780827/1250000000) ≤ Real.sin (5371/1024) ∧ Real.sin (5371/1024) ≤ (-1722849323/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-5187725909/10000000000) ≤ Real.cos (2167/1024) ∧ Real.cos (2167/1024) ≤ (-1296931477/2500000000)) ∧ ((1709824551/2000000000) ≤ Real.sin (2167/1024) ∧ Real.sin (2167/1024) ≤ (2137280689/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((84586843/625000000) ≤ Real.cos (9929/2048) ∧ Real.cos (9929/2048) ≤ (1353389489/10000000000)) ∧ ((-4953996793/5000000000) ≤ Real.sin (9929/2048) ∧ Real.sin (9929/2048) ≤ (-1981598717/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((2805436103/5000000000) ≤ Real.cos (1997/2048) ∧ Real.cos (1997/2048) ≤ (5610872207/10000000000)) ∧ ((8277566857/10000000000) ≤ Real.sin (1997/2048) ∧ Real.sin (1997/2048) ≤ (4138783429/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((-999942399/1000000000) ≤ Real.cos (1603/512) ∧ Real.cos (1603/512) ≤ (-9999423989/10000000000)) ∧ ((4293229/400000000) ≤ Real.sin (1603/512) ∧ Real.sin (1603/512) ≤ (53665363/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((1801855563/5000000000) ≤ Real.cos (5203/1024) ∧ Real.cos (5203/1024) ≤ (3603711127/10000000000)) ∧ ((-1865618033/2000000000) ≤ Real.sin (5203/1024) ∧ Real.sin (5203/1024) ≤ (-2332022541/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((4187443619/5000000000) ≤ Real.cos (37/64) ∧ Real.cos (37/64) ≤ (8374887239/10000000000)) ∧ ((5464546069/10000000000) ≤ Real.sin (37/64) ∧ Real.sin (37/64) ≤ (546454607/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp95 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 12 (by norm_num) (3/4) 12 16 (2602157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((12:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3039367/16777216) :=
  rpow_hi 12 (by norm_num) (11/16) 11 16 (3039367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt97 : ((-3006088027/5000000000) ≤ Real.cos (2269/1024) ∧ Real.cos (2269/1024) ≤ (-6012176053/10000000000)) ∧ ((1598170693/2000000000) ≤ Real.sin (2269/1024) ∧ Real.sin (2269/1024) ≤ (3995426733/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp98 : (2450541/16777216) ≤ (((13:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 13 (by norm_num) (3/4) 12 16 (2450541/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((13:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2876631/16777216) :=
  rpow_hi 13 (by norm_num) (11/16) 11 16 (2876631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt100 : ((-166150189/200000000) ≤ Real.cos (7643/2048) ∧ Real.cos (7643/2048) ≤ (-8307509449/10000000000)) ∧ ((-5566442917/10000000000) ≤ Real.sin (7643/2048) ∧ Real.sin (7643/2048) ≤ (-1391610729/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp101 : (2318053/16777216) ≤ (((14:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 14 (by norm_num) (3/4) 12 16 (2318053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((14:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (683435/4194304) :=
  rpow_hi 14 (by norm_num) (11/16) 11 16 (683435/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt103 : ((4179301067/10000000000) ≤ Real.cos (5267/1024) ∧ Real.cos (5267/1024) ≤ (1044825267/2500000000)) ∧ ((-908479183/1000000000) ≤ Real.sin (5267/1024) ∧ Real.sin (5267/1024) ≤ (-9084791829/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp104 : (2201157/16777216) ≤ (((15:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 15 (by norm_num) (3/4) 12 16 (2201157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((15:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2607099/16777216) :=
  rpow_hi 15 (by norm_num) (11/16) 11 16 (2607099/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt106 : ((1169150393/10000000000) ≤ Real.cos (2977/2048) ∧ Real.cos (2977/2048) ≤ (584575197/5000000000)) ∧ ((9931419201/10000000000) ≤ Real.sin (2977/2048) ∧ Real.sin (2977/2048) ≤ (4965709601/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp107 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 7 8 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 6 8 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt109 : ((-9736688167/10000000000) ≤ Real.cos (6905/2048) ∧ Real.cos (6905/2048) ≤ (-4868344083/5000000000)) ∧ ((-227967181/1000000000) ≤ Real.sin (6905/2048) ∧ Real.sin (6905/2048) ≤ (-2279671809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp110 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 7 8 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 6 8 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt112 : ((-75989199/78125000) ≤ Real.cos (2977/1024) ∧ Real.cos (2977/1024) ≤ (-9726617471/10000000000)) ∧ ((580566133/2500000000) ≤ Real.sin (2977/1024) ∧ Real.sin (2977/1024) ≤ (2322264533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp113 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 7 8 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 6 8 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt115 : ((4196875093/10000000000) ≤ Real.cos (1165/1024) ∧ Real.cos (1165/1024) ≤ (2098437547/5000000000)) ∧ ((9076686589/10000000000) ≤ Real.sin (1165/1024) ∧ Real.sin (1165/1024) ≤ (907668659/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp116 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 7 8 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 6 8 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt118 : ((562836179/5000000000) ≤ Real.cos (4941/1024) ∧ Real.cos (4941/1024) ≤ (1125672359/10000000000)) ∧ ((-9936441101/10000000000) ≤ Real.sin (4941/1024) ∧ Real.sin (4941/1024) ≤ (-99364411/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp119 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 7 8 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 6 8 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt121 : ((-446205223/5000000000) ≤ Real.cos (425/256) ∧ Real.cos (425/256) ≤ (-178482089/2000000000)) ∧ ((9960100581/10000000000) ≤ Real.sin (425/256) ∧ Real.sin (425/256) ≤ (4980050291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp122 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 7 8 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 6 8 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt124 : ((-1721763061/5000000000) ≤ Real.cos (8931/2048) ∧ Real.cos (8931/2048) ≤ (-3443526121/10000000000)) ∧ ((-146693811/156250000) ≤ Real.sin (8931/2048) ∧ Real.sin (8931/2048) ≤ (-9388403903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp125 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (7/8) 7 8 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 6 8 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt127 : ((314710963/5000000000) ≤ Real.cos (193/128) ∧ Real.cos (193/128) ≤ (629421927/10000000000)) ∧ ((9980171743/10000000000) ≤ Real.sin (193/128) ∧ Real.sin (193/128) ≤ (311880367/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((-4752544043/5000000000) ≤ Real.cos (7081/2048) ∧ Real.cos (7081/2048) ≤ (-1901017617/2000000000)) ∧ ((-31069761/100000000) ≤ Real.sin (7081/2048) ∧ Real.sin (7081/2048) ≤ (-3106976099/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((-1240095701/1250000000) ≤ Real.cos (193/64) ∧ Real.cos (193/64) ≤ (-9920765607/10000000000)) ∧ ((251269557/2000000000) ≤ Real.sin (193/64) ∧ Real.sin (193/64) ≤ (628173893/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((756960737/2500000000) ≤ Real.cos (2587/2048) ∧ Real.cos (2587/2048) ≤ (3027842949/10000000000)) ∧ ((9530591119/10000000000) ≤ Real.sin (2587/2048) ∧ Real.sin (2587/2048) ≤ (119132389/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((1251272211/5000000000) ≤ Real.cos (10169/2048) ∧ Real.cos (10169/2048) ≤ (2502544423/10000000000)) ∧ ((-4840900521/5000000000) ≤ Real.sin (10169/2048) ∧ Real.sin (10169/2048) ≤ (-9681801041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-238883007/1000000000) ≤ Real.cos (3711/2048) ∧ Real.cos (3711/2048) ≤ (-2388830069/10000000000)) ∧ ((2427620889/2500000000) ≤ Real.sin (3711/2048) ∧ Real.sin (3711/2048) ≤ (9710483557/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((-1878291407/10000000000) ≤ Real.cos (579/128) ∧ Real.cos (579/128) ≤ (-939145703/5000000000)) ∧ ((-1227752147/1250000000) ≤ Real.sin (579/128) ∧ Real.sin (579/128) ≤ (-392880687/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((8069445141/10000000000) ≤ Real.cos (647/1024) ∧ Real.cos (647/1024) ≤ (4034722571/5000000000)) ∧ ((2953136261/5000000000) ≤ Real.sin (647/1024) ∧ Real.sin (647/1024) ≤ (5906272523/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp135 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (7/8) 7 8 (2453337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((9:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 9 (by norm_num) (3/4) 6 8 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt137 : ((-1864222909/2000000000) ≤ Real.cos (5675/2048) ∧ Real.cos (5675/2048) ≤ (-582569659/625000000)) ∧ ((1810857783/5000000000) ≤ Real.sin (5675/2048) ∧ Real.sin (5675/2048) ≤ (3621715567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp138 : (2237275/16777216) ≤ (((10:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (7/8) 7 8 (2237275/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((10:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (745865/4194304) :=
  rpow_hi 10 (by norm_num) (3/4) 6 8 (745865/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt140 : ((902047953/10000000000) ≤ Real.cos (379/256) ∧ Real.cos (379/256) ≤ (451023977/5000000000)) ∧ ((4979616187/5000000000) ≤ Real.sin (379/256) ∧ Real.sin (379/256) ≤ (79673859/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp141 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 8 8 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 7 8 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((-1203722069/1250000000) ≤ Real.cos (6993/2048) ∧ Real.cos (6993/2048) ≤ (-9629776551/10000000000)) ∧ ((-2695812229/10000000000) ≤ Real.sin (6993/2048) ∧ Real.sin (6993/2048) ≤ (-673953057/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp144 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 8 8 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((3:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (6415625/16777216) :=
  rpow_hi 3 (by norm_num) (7/8) 7 8 (6415625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt146 : ((-9838138041/10000000000) ≤ Real.cos (6065/2048) ∧ Real.cos (6065/2048) ≤ (-245953451/250000000)) ∧ ((27999023/156250000) ≤ Real.sin (6065/2048) ∧ Real.sin (6065/2048) ≤ (1791937473/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp147 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 8 8 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((4:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (4987899/16777216) :=
  rpow_hi 4 (by norm_num) (7/8) 7 8 (4987899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((1810878543/5000000000) ≤ Real.cos (1229/1024) ∧ Real.cos (1229/1024) ≤ (3621757087/10000000000)) ∧ ((9321098411/10000000000) ≤ Real.sin (1229/1024) ∧ Real.sin (1229/1024) ≤ (2330274603/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp150 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 8 8 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((5:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1025797/4194304) :=
  rpow_hi 5 (by norm_num) (7/8) 7 8 (1025797/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt152 : ((908085009/5000000000) ≤ Real.cos (10025/2048) ∧ Real.cos (10025/2048) ≤ (1816170019/10000000000)) ∧ ((-983369343/1000000000) ≤ Real.sin (10025/2048) ∧ Real.sin (10025/2048) ≤ (-9833693429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp153 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 8 8 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((6:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3498145/16777216) :=
  rpow_hi 6 (by norm_num) (7/8) 7 8 (3498145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt155 : ((-205369071/1250000000) ≤ Real.cos (3555/2048) ∧ Real.cos (3555/2048) ≤ (-1642952567/10000000000)) ∧ ((4932056033/5000000000) ≤ Real.sin (3555/2048) ∧ Real.sin (3555/2048) ≤ (9864112067/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp156 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 7 (by norm_num) (1) 8 8 (2396743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((7:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3056747/16777216) :=
  rpow_hi 7 (by norm_num) (7/8) 7 8 (3056747/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((-1336039699/5000000000) ≤ Real.cos (9097/2048) ∧ Real.cos (9097/2048) ≤ (-2672079397/10000000000)) ∧ ((-1927277787/2000000000) ≤ Real.sin (9097/2048) ∧ Real.sin (9097/2048) ≤ (-4818194467/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 8 (by norm_num) (1) 8 8 (1048575/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((8:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (339959/2097152) :=
  rpow_hi 8 (by norm_num) (7/8) 7 8 (339959/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (2058263/16777216) ≤ (((11:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (7/8) 7 8 (2058263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((11:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (2777639/16777216) :=
  rpow_hi 11 (by norm_num) (3/4) 6 8 (2777639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (651/32) ≤ t) (h4 : t ≤ (1307/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (651/32) ≤ t ∧ t ≤ (1307/64) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (225619407271959057/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (452971682496505019/32000000000000000) := imul_nn (225619407271959057/16000000000000000) (452971682496505019/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1609397/1048576) (1666379/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3199/2048) (28491/1048576) (by norm_num) hx2
  have hc2r : (-183888343/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (359545817/10000000000) := cos_encl2 _ (3199/2048) (isub (-183888343/10000000000) (359545817/10000000000) (imul_nn (87812523/10000000000) (87844951/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-135850433/5000000000) (135850433/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (312298003/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500500251/2500000000) := sin_encl2 _ (3199/2048) (iadd (312298003/312500000) (2500500251/2500000000) (imul_nn (19523287/19531250) (2499903539/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-74589/312500000) (74589/312500000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-183888343/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (359545817/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (312298003/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2500500251/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-114181617/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6976639/312500000) := imul_px (-114181617/10000000000) (6976639/312500000) hp2 hc2 (by norm_num)
  have hi2 : (5942190733/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3105266553/5000000000) := imul_nn (5942190733/10000000000) (3105266553/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (9885818383/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (319476639/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5942190733/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3105266553/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (357598299961166439/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1435886261290381693/64000000000000000) := imul_nn (357598299961166439/16000000000000000) (1435886261290381693/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (114699/32768) (117525/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (7257/2048) (1413/32768) (by norm_num) hx3
  have hc3r : (-4685998149/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180522291/200000000) := cos_encl2 _ (7257/2048) (isub (-4685998149/5000000000) (-180522291/200000000) (imul_py (-9203333709/10000000000) (-9194777139/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-168662589/10000000000) (168662589/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1077052191/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1755426079/5000000000) := sin_encl2 _ (7257/2048) (iadd (-1077052191/2500000000) (-1755426079/5000000000) (imul_py (-3911348701/10000000000) (-3907712221/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-396860063/10000000000) (396860063/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4685998149/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-180522291/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1077052191/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1755426079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-550454479/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-989919253/2500000000) := imul_px (-550454479/1250000000) (-989919253/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-63259543/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-770089971/5000000000) := imul_px (-63259543/312500000) (-770089971/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (5482182551/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1565893859/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3917885357/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1167588291/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (451238814544220829/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (90594336499242973/3200000000000000) := imul_nn (451238814544220829/16000000000000000) (90594336499242973/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1609397/524288) (1666379/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (3199/1024) (28491/524288) (by norm_num) hx4
  have hc4r : (-10008003673/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9974146499/10000000000) := cos_encl2 _ (3199/1024) (isub (-10008003673/10000000000) (-9974146499/10000000000) (imul_py (-9998456653/10000000000) (-9983693519/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-477351/500000000) (477351/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-45989389/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (719021953/10000000000) := sin_encl2 _ (3199/1024) (iadd (-45989389/1250000000) (719021953/10000000000) (imul_nn (87711859/5000000000) (175683123/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-54333883/1000000000) (54333883/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-10008003673/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9974146499/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-45989389/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (719021953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-3858614671/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1763195883/5000000000) := imul_px (-3858614671/10000000000) (-1763195883/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-141850733/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (69305247/2500000000) := imul_px (-141850733/10000000000) (69305247/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (40589197/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (273718367/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (59000541/156250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (618446769/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (1047744080993991717/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (210353535155253193/6400000000000000) := imul_nn (1047744080993991717/32000000000000000) (210353535155253193/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1390487/1048576) (1522793/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2845/2048) (66153/1048576) (by norm_num) hx5
  have hc5r : (591145029/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2426896473/10000000000) := cos_encl2 _ (2845/2048) (isub (591145029/5000000000) (2426896473/10000000000) (imul_nn (1802795839/10000000000) (451597673/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-620505781/10000000000) (620505781/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9701958837/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4974728431/5000000000) := sin_encl2 _ (2845/2048) (iadd (9701958837/10000000000) (4974728431/5000000000) (imul_nn (9815921167/10000000000) (2458873633/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-11396233/1000000000) (11396233/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (591145029/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2426896473/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9701958837/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4974728431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (70717399/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (401309657/5000000000) := imul_nn (70717399/2000000000) (401309657/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2901560787/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (822617109/2500000000) := imul_nn (2901560787/10000000000) (822617109/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (15817239/80000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (442475373/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6677595411/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2059510647/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (1166435414466855771/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (468365925256446223/12800000000000000) := imul_nn (1166435414466855771/32000000000000000) (468365925256446223/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (5279363/1048576) (5426557/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (10455/2048) (73597/1048576) (by norm_num) hx6
  have hc6r : (1583969591/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2237158873/5000000000) := cos_encl2 _ (10455/2048) (isub (1583969591/5000000000) (2237158873/5000000000) (imul_nn (3816416659/10000000000) (3825840269/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-648477477/10000000000) (648477477/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9507733441/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8947923057/10000000000) := sin_encl2 _ (10455/2048) (iadd (-9507733441/10000000000) (-8947923057/10000000000) (imul_py (-4619603507/5000000000) (-2304112371/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-268526427/10000000000) (268526427/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1583969591/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2237158873/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9507733441/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8947923057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3227923/39062500) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (326353367/2500000000) := imul_nn (3227923/39062500) (326353367/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-693486917/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-466808261/2000000000) := imul_px (-693486917/2500000000) (-466808261/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2803503163/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1211304113/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3903647743/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5904001283/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (1266787507034400729/32000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (635826141204114657/16000000000000000) := imul_nn (1266787507034400729/32000000000000000) (635826141204114657/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1979401/1048576) (2139127/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2011/1024) (79863/1048576) (by norm_num) hx7
  have hc7r : (-4533817507/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-311561079/1000000000) := cos_encl2 _ (2011/1024) (isub (-4533817507/10000000000) (-311561079/1000000000) (imul_py (-76605377/200000000) (-3819159447/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-703548657/10000000000) (703548657/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8918853773/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1905819567/2000000000) := sin_encl2 _ (2011/1024) (iadd (8918853773/10000000000) (1905819567/2000000000) (imul_nn (4605289829/5000000000) (184747439/200000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-58345177/2000000000) (58345177/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4533817507/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-311561079/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8918853773/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1905819567/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1189760061/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-361984019/5000000000) := imul_px (-1189760061/10000000000) (-361984019/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1036227807/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1250308377/5000000000) := imul_nn (1036227807/5000000000) (1250308377/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (806871551/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2060624207/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5976103357/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (8404618037/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (1353716443632964551/32000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2717830094976710189/64000000000000000) := imul_nn (1353716443632964551/32000000000000000) (2717830094976710189/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (4827751/1048576) (4998553/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2399/512) (85401/1048576) (by norm_num) hx8
  have hc8r : (-27063571/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (27332767/500000000) := cos_encl2 _ (2399/512) (isub (-27063571/250000000) (27332767/500000000) (imul_py (-268388823/10000000000) (-267498677/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-814154017/10000000000) (814154017/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5009128291/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9941384583/10000000000) := sin_encl2 _ (2399/512) (iadd (-5009128291/5000000000) (-9941384583/10000000000) (imul_py (-2499099431/2500000000) (-9963243441/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-10929429/5000000000) (10929429/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-27063571/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (27332767/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5009128291/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9941384583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-12958091/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (65434913/5000000000) := imul_px (-12958091/500000000) (65434913/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2398380473/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1044958681/5000000000) := imul_px (-2398380473/10000000000) (-1044958681/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (677290641/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (26575739/62500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (894430721/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (252588027/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (357598299961317471/8000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2871772522579604077/64000000000000000) := imul_nn (357598299961317471/8000000000000000) (2871772522579604077/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (376065/524288) (466175/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1645/2048) (45055/524288) (by norm_num) hx9
  have hc9r : (6299882421/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1512460701/2000000000) := cos_encl2 _ (1645/2048) (isub (6299882421/10000000000) (1512460701/2000000000) (imul_nn (6918272891/10000000000) (1388782607/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-61839047/1000000000) (61839047/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (6572675923/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948176341/2500000000) := sin_encl2 _ (1645/2048) (iadd (6572675923/10000000000) (1948176341/2500000000) (imul_nn (1433881041/2000000000) (3597988041/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-298364641/5000000000) (298364641/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6299882421/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1512460701/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (6572675923/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1948176341/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (606205957/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (834800487/5000000000) := imul_nn (606205957/5000000000) (834800487/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1264911003/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1720468963/10000000000) := imul_nn (1264911003/10000000000) (1720468963/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (641748299/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2960859607/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (4842633887/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (4017584819/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (149898289553851461/3200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1504739358272191983/32000000000000000) := imul_nn (149898289553851461/3200000000000000) (1504739358272191983/32000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (187469/65536) (199283/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (6043/2048) (5907/65536) (by norm_num) hx10
  have hc10r : (-1997870291/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9607409047/10000000000) := cos_encl2 _ (6043/2048) (isub (-1997870291/2000000000) (-9607409047/10000000000) (imul_py (-4909160727/5000000000) (-1222304881/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-171030001/10000000000) (171030001/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (251211519/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (695619123/2500000000) := sin_encl2 _ (6043/2048) (iadd (251211519/2500000000) (695619123/2500000000) (imul_nn (1889807393/10000000000) (75900607/400000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-884961317/10000000000) (884961317/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-1997870291/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9607409047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (251211519/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (695619123/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-2051339933/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-854232089/5000000000) := imul_px (-2051339933/10000000000) (-854232089/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (89344771/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (571388961/10000000000) := imul_nn (89344771/5000000000) (571388961/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (515653263/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1053313759/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (5021323429/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8606558599/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (780514911295564767/16000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (3134049121548636741/64000000000000000) := imul_nn (780514911295564767/16000000000000000) (3134049121548636741/64000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (2516519/524288) (2614745/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (5011/1024) (49113/524288) (by norm_num) hx11
  have hc11r : (174486483/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2723188743/10000000000) := cos_encl2 _ (5011/1024) (isub (174486483/2000000000) (2723188743/10000000000) (imul_nn (896928953/5000000000) (450440813/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_nx (-921425491/10000000000) (921425491/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-5002562281/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1924880891/2000000000) := sin_encl2 _ (5011/1024) (iadd (-5002562281/5000000000) (-1924880891/2000000000) (imul_py (-2459085821/2500000000) (-9793185733/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-84390639/5000000000) (84390639/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (174486483/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2723188743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-5002562281/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1924880891/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (36109953/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (523745867/10000000000) := imul_nn (36109953/2500000000) (523745867/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-481066787/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-796707661/5000000000) := imul_px (-481066787/2500000000) (-796707661/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (26403723/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4737000903/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3097056281/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7013143277/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1480312783/10000000000) (-41255817/2500000000) hM hS11 (by norm_num)
  have e2 := imul_nn (15751434679/2500000000) (223783649/15625000) hT hI11 (by norm_num)
  have e3 := icmul (397209483/2500000000) (5761204537/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (12622852773/2000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (148817716629/10000000000) := iadd (12622852773/2000000000) (148817716629/10000000000) (iadd (61525425933/10000000000) (35764128023/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6714384247/5000000000) (24184610079/2500000000) hT hS11 (by norm_num)
  have f2 := imul_py (-87664291/400000000) (-77426407/1000000000) hM hI11 (by norm_num)
  have f3 := icmul (-5291734657/2500000000) (-8763784271/5000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (15865300553/5000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (120096986219/10000000000) := isub (15865300553/5000000000) (120096986219/10000000000) (isub (3550758141/2500000000) (98930047591/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-20458823/1250000000) (-36109953/10000000000) hM hr11 (by norm_num)
  have u2 := imul_px (-9824285791/2500000000) (-8104010739/2500000000) hT hi11 (by norm_num)
  have hY := iadd (-9865203437/2500000000) (-32452152909/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (117537897/400000000) (2673968157/2500000000) hT hr11 (by norm_num)
  have v2 := imul_nx (39835383/1000000000) (150333371/2500000000) hM hi11 (by norm_num)
  have hYI := isub (2337113941/10000000000) (5148759399/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4172873535157/10000000000) (-423977/1024) hm hsq (by norm_num)
  have hwi := imul_nn (1953/256) (1307/128) hT h2s (by norm_num)
  have g1 := imul_py (-54638131689/2500000000) (-29901932701/5000000000) hw hr11 (by norm_num)
  have g2 := imul_px (-9824285791/5000000000) (-3039004027/2500000000) hwi hi11 (by norm_num)
  have hZ := iadd (-119100549169/5000000000) (-7195988151/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (137739723/1250000000) (2673968157/5000000000) hwi hr11 (by norm_num)
  have g4 := imul_nx (659737742163/10000000000) (802972345647/10000000000) hw hi11 (by norm_num)
  have hZI := isub (-801870427863/10000000000) (-654389805849/10000000000) g3 g4 (by norm_num)
  have hPR2 : (77535786543/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (84001486443/5000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10253532869/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (712318317/62500000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (77535786543/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10253532869/5000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (11/16) (3/4) (1307/64) (3226731/16777216) (77535786543/10000000000) (10253532869/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (1307/64) ≤ t) (h4 : t ≤ (2619/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1307/64) ≤ t ∧ t ≤ (2619/128) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2r : (452971682495315649/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (907676232944412123/64000000000000000) := imul_nn (452971682495315649/32000000000000000) (907676232944412123/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (416545/262144) (423647/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1641/1024) (3551/262144) (by norm_num) hx2
  have hc2r : (-90553143/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-181953273/10000000000) := cos_encl2 _ (1641/1024) (isub (-90553143/2000000000) (-181953273/10000000000) (imul_py (-158687027/5000000000) (-158672467/5000000000) pt30.1 hd2.1 (by norm_num)) (imul_px (-135391661/10000000000) (135391661/10000000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4994873131/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999261563/10000000000) := sin_encl2 _ (1641/1024) (iadd (4994873131/5000000000) (9999261563/10000000000) (imul_nn (312313919/312500000) (9994962417/10000000000) pt30.2 hd2.1 (by norm_num)) (imul_nx (-2149573/5000000000) (2149573/5000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-90553143/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-181953273/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4994873131/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9999261563/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-73395577/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5649001/500000000) := imul_px (-73395577/2500000000) (-5649001/500000000) hp2 hc2 (by norm_num)
  have hi2 : (3101460401/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (129674407/200000000) := imul_nn (3101460401/5000000000) (129674407/200000000) hp2 hs2 (by norm_num)
  have hS2 : (2426604423/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (494350999/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3101460401/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (129674407/200000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp34 rp35 h1 h2
  have hx3r : (717943130644000823/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2877265584024108381/128000000000000000) := imul_nn (717943130644000823/32000000000000000) (2877265584024108381/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (939985/262144) (951343/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (1847/512) (5679/262144) (by norm_num) hx3
  have hc3r : (-2257949879/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8835092271/10000000000) := cos_encl2 _ (1847/512) (isub (-2257949879/2500000000) (-8835092271/10000000000) (imul_py (-4467247083/5000000000) (-8932397621/10000000000) pt33.1 hd3.1 (by norm_num)) (imul_nx (-1946107/200000000) (1946107/200000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-73206127/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4297030339/10000000000) := sin_encl2 _ (1847/512) (iadd (-73206127/156250000) (-4297030339/10000000000) (imul_py (-561454779/1250000000) (-898116847/2000000000) pt33.2 hd3.1 (by norm_num)) (imul_nx (-24194237/1250000000) (24194237/1250000000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2257949879/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8835092271/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-73206127/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4297030339/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4545415711/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-415135719/1000000000) := imul_px (-4545415711/10000000000) (-415135719/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2357907289/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-504762917/2500000000) := imul_px (-2357907289/10000000000) (-504762917/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (5161001981/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (573566279/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3845013513/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2232334341/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4r : (905943364991239053/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (181535246588766141/6400000000000000) := imul_nn (905943364991239053/32000000000000000) (181535246588766141/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (416545/131072) (423647/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (1641/512) (3551/131072) (by norm_num) hx4
  have hc4r : (-1249630333/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9959004337/10000000000) := cos_encl2 _ (1641/512) (isub (-1249630333/1250000000) (-9959004337/10000000000) (imul_py (-9979854743/10000000000) (-4988096129/5000000000) pt36.1 hd4.1 (by norm_num)) (imul_nx (-17187921/10000000000) (17187921/10000000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-226200593/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-363821493/10000000000) := sin_encl2 _ (1641/512) (iadd (-226200593/2500000000) (-363821493/10000000000) (imul_py (-634428347/10000000000) (-317097759/5000000000) pt36.2 hd4.1 (by norm_num)) (imul_nx (-10814961/400000000) (10814961/400000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-1249630333/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9959004337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-226200593/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-363821493/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-2101620111/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-3839719867/10000000000) := imul_px (-2101620111/5000000000) (-3839719867/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-95105669/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-140272317/10000000000) := imul_px (-95105669/2500000000) (-140272317/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (957761759/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1895942923/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3464590837/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (864879273/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5r : (2103535351550149269/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (421511789266723881/12800000000000000) := imul_nn (2103535351550149269/64000000000000000) (421511789266723881/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (380583/262144) (397145/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (1519/1024) (8281/262144) (by norm_num) hx5
  have hc5r : (111548357/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (118755607/1000000000) := cos_encl2 _ (1519/1024) (isub (111548357/2000000000) (118755607/1000000000) (imul_nn (872431169/10000000000) (436433343/5000000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-39336173/1250000000) (39336173/1250000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (2482322119/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9989405779/10000000000) := sin_encl2 _ (1519/1024) (iadd (2482322119/2500000000) (9989405779/10000000000) (imul_nn (4978430953/5000000000) (9961832349/10000000000) pt39.2 hd5.1 (by norm_num)) (imul_px (-2757343/1000000000) (2757343/1000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (111548357/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (118755607/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (2482322119/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9989405779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (184455303/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (434308233/10000000000) := imul_nn (184455303/10000000000) (434308233/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3283795419/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (365328533/1000000000) := imul_nn (3283795419/10000000000) (365328533/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (571108531/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (582562789/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (421774141/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1595536339/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp43 rp44 h1 h2
  have hx6r : (2341829626279847147/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (938523609982121391/25600000000000000) := imul_nn (2341829626279847147/64000000000000000) (938523609982121391/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (1356533/262144) (1374987/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5335/1024) (9227/262144) (by norm_num) hx6
  have hc6r : (2230337189/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5082235383/10000000000) := cos_encl2 _ (5335/1024) (isub (2230337189/5000000000) (5082235383/10000000000) (imul_nn (2384988283/5000000000) (954586639/2000000000) pt42.1 hd6.1 (by norm_num)) (imul_nx (-77325547/2500000000) (77325547/2500000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-895543911/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8613998241/10000000000) := sin_encl2 _ (5335/1024) (iadd (-895543911/1000000000) (-8613998241/10000000000) (imul_py (-8787440397/10000000000) (-4390998477/5000000000) pt42.2 hd6.1 (by norm_num)) (imul_px (-167998713/10000000000) (167998713/10000000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2230337189/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (5082235383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-895543911/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8613998241/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1301431589/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (829240377/5000000000) := imul_nn (1301431589/10000000000) (829240377/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1461209713/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-251319161/1000000000) := imul_px (-1461209713/5000000000) (-251319161/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (2443648651/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (398873191/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (382596683/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1092898017/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7r : (2543304564814073353/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1274084670094549569/32000000000000000) := imul_nn (2543304564814073353/64000000000000000) (1274084670094549569/32000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2139113/1048576) (2219031/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (133/64) (39959/1048576) (by norm_num) hx7
  have hc7r : (-648940169/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90436667/200000000) := cos_encl2 _ (133/64) (isub (-648940169/1250000000) (-90436667/200000000) (imul_py (-4858441221/10000000000) (-4854913481/10000000000) pt45.1 hd7.1 (by norm_num)) (imul_px (-333080131/10000000000) (333080131/10000000000) pt45.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4274481693/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8925599589/10000000000) := sin_encl2 _ (133/64) (iadd (4274481693/5000000000) (8925599589/10000000000) (imul_nn (8734108243/10000000000) (2185113683/2500000000) pt45.2 hd7.1 (by norm_num)) (imul_nx (-185144857/10000000000) (185144857/10000000000) pt45.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-648940169/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-90436667/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4274481693/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8925599589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1538539237/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1186613841/10000000000) := imul_px (-1538539237/10000000000) (-1186613841/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2243408259/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (82661133/312500000) := imul_nn (2243408259/10000000000) (82661133/312500000) hp7 hs7 (by norm_num)
  have hS7 : (452554707/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2802118069/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6069375089/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (8109646341/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp49 rp50 h1 h2
  have hx8r : (2717830094974323607/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5446057397661824013/128000000000000000) := imul_nn (2717830094974323607/64000000000000000) (5446057397661824013/128000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (1249635/262144) (1270941/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (4923/1024) (10653/262144) (by norm_num) hx8
  have hc8r : (272759913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (677690963/5000000000) := cos_encl2 _ (4923/1024) (isub (272759913/5000000000) (677690963/5000000000) (imul_nn (950058309/10000000000) (950843443/10000000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-404538483/10000000000) (404538483/10000000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4996666273/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9907832037/10000000000) := sin_encl2 _ (4923/1024) (iadd (-4996666273/5000000000) (-9907832037/10000000000) (imul_py (-4977346099/5000000000) (-1989294477/2000000000) pt48.2 hd8.1 (by norm_num)) (imul_px (-9660087/2500000000) (9660087/2500000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (272759913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (677690963/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4996666273/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9907832037/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (130597819/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (46189223/1250000000) := imul_nn (130597819/10000000000) (46189223/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-2724452829/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1185970887/5000000000) := imul_px (-2724452829/10000000000) (-1185970887/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1035707233/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3171631853/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (167246113/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5737704567/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp52 rp53 h1 h2
  have hx9r : (717943130644304047/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (5754531168045893709/128000000000000000) := imul_nn (717943130644304047/16000000000000000) (5754531168045893709/128000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (466167/524288) (511241/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1909/2048) (22537/524288) (by norm_num) hx9
  have hc9r : (1122124597/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3153195271/5000000000) := cos_encl2 _ (1909/2048) (isub (1122124597/2000000000) (3153195271/5000000000) (imul_nn (238230119/400000000) (745157569/1250000000) pt51.1 hd9.1 (by norm_num)) (imul_px (-34512999/1000000000) (34512999/1000000000) pt51.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (3882620223/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4142579403/5000000000) := sin_encl2 _ (1909/2048) (iadd (3882620223/5000000000) (4142579403/5000000000) (imul_nn (8021490693/10000000000) (8028908559/10000000000) pt51.2 hd9.1 (by norm_num)) (imul_px (-256250247/10000000000) (256250247/10000000000) pt51.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1122124597/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3153195271/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (3882620223/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4142579403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (123870841/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (798637301/5000000000) := imul_nn (123870841/1000000000) (798637301/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1714402959/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (52461363/250000000) := imul_nn (1714402959/10000000000) (52461363/250000000) hp9 hs9 (by norm_num)
  have hS9 : (2274415643/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (953781291/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5059325219/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7836159087/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp55 rp56 h1 h2
  have hx10r : (300947871654199477/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3015235179276871311/64000000000000000) := imul_nn (300947871654199477/6400000000000000) (3015235179276871311/64000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (99641/32768) (102599/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (395/128) (1479/32768) (by norm_num) hx10
  have hc10r : (-5004811891/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2487309739/2500000000) := cos_encl2 _ (395/128) (isub (-5004811891/5000000000) (-2487309739/2500000000) (imul_py (-9984516517/10000000000) (-9974346221/10000000000) pt54.1 hd10.1 (by norm_num)) (imul_px (-5021453/2000000000) (5021453/2000000000) pt54.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1313019/125000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (251730097/2500000000) := sin_encl2 _ (395/128) (iadd (1313019/125000000) (251730097/2500000000) (imul_nn (277848823/5000000000) (278132131/5000000000) pt54.2 hd10.1 (by norm_num)) (imul_nx (-225328063/5000000000) (225328063/5000000000) pt54.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-5004811891/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2487309739/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1313019/125000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (251730097/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-18989257/80000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2043099759/10000000000) := imul_px (-18989257/80000000) (-2043099759/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (5392631/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (11938929/500000000) := imul_nn (5392631/2500000000) (11938929/500000000) hp10 hs10 (by norm_num)
  have hS10 : (-49620741/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (340725837/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (5080895743/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8074937667/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp58 rp59 h1 h2
  have hx11r : (1567024560773123119/32000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6280087719461269797/128000000000000000) := imul_nn (1567024560773123119/32000000000000000) (6280087719461269797/128000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (2614737/524288) (2663983/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (5155/1024) (24623/524288) (by norm_num) hx11
  have hc11r : (2713630891/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (902049591/2500000000) := cos_encl2 _ (5155/1024) (isub (2713630891/10000000000) (902049591/2500000000) (imul_nn (126366827/400000000) (158132929/500000000) pt57.1 hd11.1 (by norm_num)) (imul_nx (-55692473/1250000000) (55692473/1250000000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-4817619569/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-186554211/200000000) := sin_encl2 _ (5155/1024) (iadd (-4817619569/5000000000) (-186554211/200000000) (imul_py (-9486705999/10000000000) (-9476243689/10000000000) pt57.2 hd11.1 (by norm_num)) (imul_px (-148533139/10000000000) (148533139/10000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (2713630891/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (902049591/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-4817619569/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-186554211/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (260953407/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (32246327/400000000) := imul_nn (260953407/5000000000) (32246327/400000000) hp11 hc11 (by norm_num)
  have hi11 : (-1076371919/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-89698929/500000000) := imul_px (-1076371919/5000000000) (-89698929/500000000) hp11 hs11 (by norm_num)
  have hS11 : (105666333/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3531964871/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (585630381/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6280959087/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp61 rp62 h1 h2
  have hx12r : (3247772991271691341/64000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (6507970515797110767/128000000000000000) := imul_nn (3247772991271691341/64000000000000000) (6507970515797110767/128000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (503889/1048576) (606127/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (271/512) (51119/1048576) (by norm_num) hx12
  have hc12r : (8375209811/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (887777923/1000000000) := cos_encl2 _ (271/512) (isub (8375209811/10000000000) (887777923/1000000000) (imul_nn (8621365937/10000000000) (134869111/156250000) pt60.1 hd12.1 (by norm_num)) (imul_px (-123078063/5000000000) (123078063/5000000000) pt60.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (2311233093/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (5470064751/10000000000) := sin_encl2 _ (271/512) (iadd (2311233093/5000000000) (5470064751/10000000000) (imul_nn (2521632693/5000000000) (5049265551/10000000000) pt60.2 hd12.1 (by norm_num)) (imul_px (-525999/12500000) (525999/12500000) pt60.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (8375209811/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (887777923/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (2311233093/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5470064751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (758626891/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (1878522261/10000000000) := imul_nn (758626891/5000000000) (1878522261/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (837406401/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1157455951/10000000000) := imul_nn (837406401/10000000000) (1157455951/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (969959557/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1352621783/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1882779153/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3719207519/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp64 rp65 h1 h2
  have hx13r : (3352388810201002893/64000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (671760236719410417/12800000000000000) := imul_nn (3352388810201002893/64000000000000000) (671760236719410417/12800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (277251/131072) (290429/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4435/2048) (6589/131072) (by norm_num) hx13
  have hc13r : (-3009623229/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1294848407/2500000000) := cos_encl2 _ (4435/2048) (isub (-3009623229/5000000000) (-1294848407/2500000000) (imul_py (-1400714941/2500000000) (-2797890161/5000000000) pt63.1 hd13.1 (by norm_num)) (imul_px (-208193347/5000000000) (208193347/5000000000) pt63.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (7990870253/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (342585943/400000000) := sin_encl2 _ (4435/2048) (iadd (7990870253/10000000000) (342585943/400000000) (imul_nn (1654505293/2000000000) (8282992363/10000000000) pt63.2 hd13.1 (by norm_num)) (imul_nx (-70414053/2500000000) (70414053/2500000000) pt63.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3009623229/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1294848407/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (7990870253/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (342585943/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1211512297/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-444030117/5000000000) := imul_px (-1211512297/10000000000) (-444030117/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (685058389/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (172383323/1000000000) := imul_nn (685058389/5000000000) (172383323/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (728406817/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (2261213449/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1283918771/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2290562067/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-1695910087/10000000000) (-22762713/1000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (52440057303/5000000000) (46867047293/2500000000) hT hI13 (by norm_num)
  have e3 := icmul (-15749659861/10000000000) (-5772391521/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (43717272329/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (175695779/10000000) := iadd (43717272329/5000000000) (175695779/10000000) (iadd (103184204519/10000000000) (93620281021/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2975086593/2000000000) (92533094109/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-3435843101/10000000000) (-1604898463/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (8905759057/5000000000) (2240983199/1000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-2964750281/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (9769677387/1250000000) := isub (-2964750281/5000000000) (9769677387/1250000000) (isub (4120082857/2500000000) (9596893721/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (277518823/10000000000) (56789639/1250000000) hM hr13 (by norm_num)
  have u2 := imul_nn (1119214143/400000000) (1763562199/500000000) hT hi13 (by norm_num)
  have hY := iadd (14128936199/5000000000) (8931390273/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2478867739/1000000000) (-18135855091/10000000000) hT hr13 (by norm_num)
  have v2 := imul_py (-323218731/5000000000) (-428161493/10000000000) hM hi13 (by norm_num)
  have hYI := isub (-24360515897/10000000000) (-17489417629/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-418907775879/1000000000) (-1043120727539/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (1307/256) (7857/1024) hT h2s (by norm_num)
  have g1 := imul_nx (74108322991/2000000000) (507511921787/10000000000) hw hr13 (by norm_num)
  have g2 := imul_nn (6995088393/10000000000) (13226716493/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (94384175837/2500000000) (13018465957/250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4647877011/5000000000) (-1133490943/2500000000) hwi hr13 (by norm_num)
  have g4 := imul_py (-361063572183/5000000000) (-35729930257/625000000) hw hi13 (by norm_num)
  have hZI := isub (56238313009/1000000000) (358796590297/5000000000) g3 g4 (by norm_num)
  have hPR2 : (4499491949/625000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (41226227749/2500000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1605057079/2500000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (94937633331/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4499491949/625000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1605057079/2500000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (5/8) (11/16) (2619/128) (1688401/8388608) (4499491949/625000000) (1605057079/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (2619/128) ≤ t) (h4 : t ≤ (41/2)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2619/128) ≤ t ∧ t ≤ (41/2) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2r : (907676232942028833/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (14209517201497097/1000000000000000) := imul_nn (907676232942028833/64000000000000000) (14209517201497097/1000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1694121/1048576) (1722967/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3337/2048) (14423/1048576) (by norm_num) hx2
  have hc2r : (-722959111/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-448278987/10000000000) := cos_encl2 _ (3337/2048) (isub (-722959111/10000000000) (-448278987/10000000000) (imul_py (-2342587/40000000) (-146397837/2500000000) pt66.1 hd2.1 (by norm_num)) (imul_px (-137312361/10000000000) (137312361/10000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9973836327/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4995445823/5000000000) := sin_encl2 _ (3337/2048) (iadd (9973836327/10000000000) (4995445823/5000000000) (imul_nn (311934119/312500000) (1996567233/2000000000) pt66.2 hd2.1 (by norm_num)) (imul_nx (-8055481/10000000000) (8055481/10000000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-722959111/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-448278987/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9973836327/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4995445823/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-468781087/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-278349317/10000000000) := imul_px (-468781087/10000000000) (-278349317/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3096520933/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (6478293129/10000000000) := imul_nn (3096520933/5000000000) (6478293129/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (9531218913/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (9721650683/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3096520933/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (6478293129/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp34 rp35 h1 h2
  have hx3r : (1438632792009669591/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (45043103835428959/2000000000000000) := imul_nn (1438632792009669591/64000000000000000) (45043103835428959/2000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3805053/1048576) (3850371/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1869/512) (22659/1048576) (by norm_num) hx3
  have hc3r : (-8838571747/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1078250349/1250000000) := cos_encl2 _ (1869/512) (isub (-8838571747/10000000000) (-1078250349/1250000000) (imul_py (-8733306801/10000000000) (-4365633869/5000000000) pt67.1 hd3.1 (by norm_num)) (imul_nx (-52632473/5000000000) (52632473/5000000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-5059999009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1170355063/2500000000) := sin_encl2 _ (1869/512) (iadd (-5059999009/10000000000) (-1170355063/2500000000) (imul_py (-4871278307/10000000000) (-2435070477/5000000000) pt67.2 hd3.1 (by norm_num)) (imul_nx (-94360351/5000000000) (94360351/5000000000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8838571747/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1078250349/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-5059999009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1170355063/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4448170357/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4053112023/10000000000) := imul_px (-4448170357/10000000000) (-4053112023/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2546535599/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-274958187/1250000000) := imul_px (-2546535599/10000000000) (-274958187/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (1270762139/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (283426933/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3646506267/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4278627633/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4r : (1815352465885275501/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (2841903440297599/100000000000000) := imul_nn (1815352465885275501/64000000000000000) (2841903440297599/100000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1694571/524288) (1723029/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (6675/2048) (14229/524288) (by norm_num) hx4
  have hc4r : (-9962697011/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2473827141/2500000000) := cos_encl2 _ (6675/2048) (isub (-9962697011/10000000000) (-2473827141/2500000000) (imul_py (-1986166291/2000000000) (-248179353/250000000) pt68.1 hd4.1 (by norm_num)) (imul_nx (-7966389/2500000000) (7966389/2500000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-288730343/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-904180451/10000000000) := sin_encl2 _ (6675/2048) (iadd (-288730343/2000000000) (-904180451/10000000000) (imul_py (-1174132289/10000000000) (-1173699877/10000000000) pt68.2 hd4.1 (by norm_num)) (imul_nx (-134759713/5000000000) (134759713/5000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-9962697011/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2473827141/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-288730343/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-904180451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-130899989/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-3815161797/10000000000) := imul_px (-130899989/312500000) (-3815161797/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-606981001/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-34860911/1000000000) := imul_px (-606981001/10000000000) (-34860911/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (223562227/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1853376863/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1519762633/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3930018523/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5r : (4215117892662464373/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (6598695440983459/200000000000000) := imul_nn (4215117892662464373/128000000000000000) (6598695440983459/200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1587795/1048576) (1654189/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1583/1024) (33197/1048576) (by norm_num) hx5
  have hc5r : (-33832367/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (56544631/1000000000) := cos_encl2 _ (1583/1024) (isub (-33832367/5000000000) (56544631/1000000000) (imul_nn (124414203/5000000000) (24895317/1000000000) pt69.1 hd5.1 (by norm_num)) (imul_px (-15824657/500000000) (15824657/500000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (4992004523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2501195569/2500000000) := sin_encl2 _ (1583/1024) (iadd (4992004523/5000000000) (2501195569/2500000000) (imul_nn (4995945343/5000000000) (2499225159/2500000000) pt69.2 hd5.1 (by norm_num)) (imul_px (-197041/250000000) (197041/250000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-33832367/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (56544631/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (4992004523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2501195569/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-989843/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (12924547/625000000) := imul_px (-989843/400000000) (12924547/625000000) hp5 hc5 (by norm_num)
  have hi5 : (1650946251/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3658908761/10000000000) := imul_nn (1650946251/5000000000) (3658908761/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (869502833/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (412033923/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (792677221/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1897231821/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp43 rp44 h1 h2
  have hx6r : (4692618049905829899/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (14692427647677349/400000000000000) := imul_nn (4692618049905829899/128000000000000000) (14692427647677349/400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (171873/32768) (174175/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (5407/1024) (1151/32768) (by norm_num) hx6
  have hc6r : (5079055383/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (354663867/625000000) := cos_encl2 _ (5407/1024) (isub (5079055383/10000000000) (354663867/625000000) (imul_nn (2687589803/5000000000) (5378497649/10000000000) pt70.1 hd6.1 (by norm_num)) (imul_nx (-296124223/10000000000) (296124223/10000000000) pt70.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8619330721/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8236282589/10000000000) := sin_encl2 _ (5407/1024) (iadd (-8619330721/10000000000) (-8236282589/10000000000) (imul_py (-8430407051/10000000000) (-8425206259/10000000000) pt70.2 hd6.1 (by norm_num)) (imul_px (-18892367/1000000000) (18892367/1000000000) pt70.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (5079055383/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (354663867/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8619330721/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8236282589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (23153881/156250000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1851793641/10000000000) := imul_nn (23153881/156250000) (1851793641/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1406368757/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1201495271/5000000000) := imul_px (-1406368757/5000000000) (-1201495271/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2351351217/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (488995407/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1764340127/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2592968371/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7r : (5096338680373418601/128000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (19945579027826091/500000000000000) := imul_nn (5096338680373418601/128000000000000000) (19945579027826091/500000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (277291/131072) (287317/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4411/2048) (5013/131072) (by norm_num) hx7
  have hc7r : (-5824692939/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5182102399/10000000000) := cos_encl2 _ (4411/2048) (isub (-5824692939/10000000000) (-5182102399/10000000000) (imul_py (-1101082191/2000000000) (-5501384383/10000000000) pt71.1 hd7.1 (by norm_num)) (imul_px (-4988781/156250000) (4988781/156250000) pt71.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (325256567/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8558641431/10000000000) := sin_encl2 _ (4411/2048) (iadd (325256567/400000000) (8558641431/10000000000) (imul_nn (333678999/400000000) (8348080631/10000000000) pt71.2 hd7.1 (by norm_num)) (imul_nx (-263201/12500000) (263201/12500000) pt71.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5824692939/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5182102399/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (325256567/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8558641431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-863091763/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-679940409/5000000000) := imul_px (-863091763/5000000000) (-679940409/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1066917759/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (39631343/156250000) := imul_nn (1066917759/5000000000) (39631343/156250000) hp7 hs7 (by norm_num)
  have hS7 : (625167691/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1276041219/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1415628943/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3861171347/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp49 rp50 h1 h2
  have hx8r : (5446057397657041719/128000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (85257103208909807/2000000000000000) := imul_nn (5446057397657041719/128000000000000000) (85257103208909807/2000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (5083387/1048576) (5168901/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2503/512) (42757/1048576) (by norm_num) hx8
  have hc8r : (1350811817/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1077578059/5000000000) := cos_encl2 _ (2503/512) (isub (1350811817/10000000000) (1077578059/5000000000) (imul_nn (1752254991/10000000000) (109607059/625000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-200721587/5000000000) (200721587/5000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4958266753/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1220666143/1250000000) := sin_encl2 _ (2503/512) (iadd (-4958266753/5000000000) (-1220666143/1250000000) (imul_py (-9845023663/10000000000) (-9836838987/10000000000) pt72.2 hd8.1 (by norm_num)) (imul_px (-71509843/10000000000) (71509843/10000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1350811817/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (1077578059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4958266753/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1220666143/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (161692637/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (587553867/10000000000) := imul_nn (161692637/5000000000) (587553867/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-675878833/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-584456621/2500000000) := imul_px (-675878833/2500000000) (-584456621/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (189710593/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (627927261/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (73975011/250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (538451621/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp52 rp53 h1 h2
  have hx9r : (1438632792010277199/32000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (90086207670821551/2000000000000000) := imul_nn (1438632792010277199/32000000000000000) (90086207670821551/2000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1022333/1048576) (1112707/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2085/2048) (45187/1048576) (by norm_num) hx9
  have hc9r : (4878483179/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808446979/5000000000) := cos_encl2 _ (2085/2048) (isub (4878483179/10000000000) (2808446979/5000000000) (imul_nn (5245251111/10000000000) (2625063013/5000000000) pt73.1 hd9.1 (by norm_num)) (imul_px (-91691983/2500000000) (91691983/2500000000) pt73.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (517299661/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1092148973/1250000000) := sin_encl2 _ (2085/2048) (iadd (517299661/625000000) (1092148973/1250000000) (imul_nn (4251520917/5000000000) (4255472263/5000000000) pt73.2 hd9.1 (by norm_num)) (imul_px (-113123629/5000000000) (113123629/5000000000) pt73.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4878483179/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2808446979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (517299661/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1092148973/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1077067227/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (711319891/5000000000) := imul_nn (1077067227/10000000000) (711319891/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (182734343/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2212944859/10000000000) := imul_nn (182734343/1000000000) (2212944859/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (63300631/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4562276087/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (478634387/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7597461069/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp55 rp56 h1 h2
  have hx10r : (603047035854895509/12800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (47202994406396229/1000000000000000) := imul_nn (603047035854895509/12800000000000000) (47202994406396229/1000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (1641413/524288) (1688635/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (813/256) (23611/524288) (by norm_num) hx10
  have hc10r : (-5004774951/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9968628071/10000000000) := cos_encl2 _ (813/256) (isub (-5004774951/5000000000) (-9968628071/10000000000) (imul_py (-9994156269/10000000000) (-1248002713/1250000000) pt74.1 hd10.1 (by norm_num)) (imul_nx (-15393633/10000000000) (15393633/10000000000) pt74.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-791900283/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (54304087/5000000000) := sin_encl2 _ (813/256) (iadd (-791900283/10000000000) (54304087/5000000000) (imul_py (-170909683/5000000000) (-341472743/10000000000) pt74.2 hd10.1 (by norm_num)) (imul_nx (-450080917/10000000000) (450080917/10000000000) pt74.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-5004774951/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9968628071/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-791900283/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (54304087/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-474727921/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2047081359/10000000000) := imul_px (-474727921/2000000000) (-2047081359/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-187789251/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (25755071/10000000000) := imul_px (-187789251/10000000000) (25755071/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-348019413/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (314399341/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (4598554619/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (381160807/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp58 rp59 h1 h2
  have hx11r : (3140043859728239823/64000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (98313706184769783/2000000000000000) := imul_nn (3140043859728239823/64000000000000000) (98313706184769783/2000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (1331923/262144) (1356589/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (5251/1024) (12333/262144) (by norm_num) hx11
  have hc11r : (3601950209/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4467275863/10000000000) := cos_encl2 _ (5251/1024) (isub (3601950209/10000000000) (4467275863/10000000000) (imul_nn (2016189629/5000000000) (2018423407/5000000000) pt75.1 hd11.1 (by norm_num)) (imul_nx (-430429049/10000000000) (430429049/10000000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-9338901957/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8948936499/10000000000) := sin_encl2 _ (5251/1024) (iadd (-9338901957/10000000000) (-8948936499/10000000000) (imul_py (-9148981791/10000000000) (-1827771333/2000000000) pt75.2 hd11.1 (by norm_num)) (imul_px (-94960083/5000000000) (94960083/5000000000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (3601950209/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (4467275863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-9338901957/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8948936499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (173188841/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (998096721/10000000000) := imul_nn (173188841/2500000000) (998096721/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-1043267497/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-1721129779/10000000000) := imul_px (-1043267497/5000000000) (-1721129779/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (344735951/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3513291449/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (20096157/80000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (5902086361/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp61 rp62 h1 h2
  have hx12r : (6507970515792317997/128000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (101881172641344613/2000000000000000) := imul_nn (6507970515792317997/128000000000000000) (101881172641344613/2000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (605883/1048576) (707909/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1283/2048) (51013/1048576) (by norm_num) hx12
  have hc12r : (3903119369/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4193138971/5000000000) := cos_encl2 _ (1283/2048) (isub (3903119369/5000000000) (4193138971/5000000000) (imul_nn (8091464943/10000000000) (8101051737/10000000000) pt76.1 hd12.1 (by norm_num)) (imul_px (-57045241/2000000000) (57045241/2000000000) pt76.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (5461793243/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (78212003/125000000) := sin_encl2 _ (1283/2048) (iadd (5461793243/10000000000) (78212003/125000000) (imul_nn (1463976923/2500000000) (5862845791/10000000000) pt76.2 hd12.1 (by norm_num)) (imul_px (-394114449/10000000000) (394114449/10000000000) pt76.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (3903119369/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (4193138971/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (5461793243/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (78212003/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (141417893/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (221815183/1250000000) := imul_nn (141417893/1000000000) (221815183/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (123682371/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (661980817/5000000000) := imul_nn (123682371/1250000000) (661980817/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (1758914881/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (5287812913/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3501478593/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1445209599/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp64 rp65 h1 h2
  have hx13r : (6717602367189308781/128000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (10516292365595963/200000000000000) := imul_nn (6717602367189308781/128000000000000000) (10516292365595963/200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (1161707/524288) (1214485/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4641/2048) (26389/524288) (by norm_num) hx13
  have hc13r : (-6792770921/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-60116911/100000000) := cos_encl2 _ (4641/2048) (isub (-6792770921/10000000000) (-60116911/100000000) (imul_py (-1281257691/2000000000) (-3199086783/5000000000) pt77.1 hd13.1 (by norm_num)) (imul_px (-193241233/5000000000) (193241233/5000000000) pt77.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (367316631/500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (8000954767/10000000000) := sin_encl2 _ (4641/2048) (iadd (367316631/500000000) (8000954767/10000000000) (imul_nn (1533756097/2000000000) (3839253451/5000000000) pt77.2 hd13.1 (by norm_num)) (imul_nx (-64489573/2000000000) (64489573/2000000000) pt77.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6792770921/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-60116911/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (367316631/500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (8000954767/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1367201951/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-128845773/1250000000) := imul_px (-1367201951/10000000000) (-128845773/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (1259604181/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1610376839/10000000000) := imul_nn (1259604181/10000000000) (1610376839/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (39171293/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (4257046729/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2380541387/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4418212417/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp79 rp80 h1 h2
  have hx14r : (86396139328248801/1600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (13525168814282779/250000000000000) := imul_nn (86396139328248801/1600000000000000) (13525168814282779/250000000000000) hT hL14 (by norm_num)
  have hx14 := ared 8 (3913389/1048576) (4021587/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (7749/2048) (54099/1048576) (by norm_num) hx14
  have hc14r : (-8317384113/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3844384977/5000000000) := cos_encl2 _ (7749/2048) (isub (-8317384113/10000000000) (-3844384977/5000000000) (imul_py (-2002101567/2500000000) (-7997747799/10000000000) pt78.1 hd14.1 (by norm_num)) (imul_nx (-61795569/2000000000) (61795569/2000000000) pt78.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-6401951573/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1113525683/2000000000) := sin_encl2 _ (7749/2048) (iadd (-6401951573/10000000000) (-1113525683/2000000000) (imul_py (-1197755051/2000000000) (-5980804733/10000000000) pt78.2 hd14.1 (by norm_num)) (imul_nx (-206588159/5000000000) (206588159/5000000000) pt78.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-8317384113/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3844384977/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-6401951573/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1113525683/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-399573847/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-156604197/1250000000) := imul_px (-399573847/2500000000) (-156604197/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1230219687/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-907207767/10000000000) := imul_px (-1230219687/10000000000) (-907207767/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-603291229/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (3004213153/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (3530863087/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (7929217067/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1303547/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp82 rp83 h1 h2
  have hx15r : (7092383476684228749/128000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (433711165020419/7812500000000) := imul_nn (7092383476684228749/128000000000000000) (433711165020419/7812500000000) hT hL15 (by norm_num)
  have hx15 := ared 8 (5393621/1048576) (5504811/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (10643/2048) (55595/1048576) (by norm_num) hx15
  have hc15r : (4180925069/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (5125873269/10000000000) := cos_encl2 _ (10643/2048) (isub (4180925069/10000000000) (5125873269/10000000000) (imul_nn (4650126611/10000000000) (4656671727/10000000000) pt81.1 hd15.1 (by norm_num)) (imul_nx (-234600771/5000000000) (234600771/5000000000) pt81.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1819298771/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4295133199/5000000000) := sin_encl2 _ (10643/2048) (iadd (-1819298771/2000000000) (-4295133199/5000000000) (imul_py (-4424799669/5000000000) (-1767432183/2000000000) pt81.2 hd15.1 (by norm_num)) (imul_px (-246894517/10000000000) (246894517/10000000000) pt81.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4180925069/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5125873269/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1819298771/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4295133199/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (324847241/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (943433289/10000000000) := imul_nn (324847241/5000000000) (943433289/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-334847729/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-166860461/1250000000) := imul_px (-334847729/2000000000) (-166860461/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (-69610997/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1973823221/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (928312221/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (6594333379/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (-185045927/1250000000) (208832991/10000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (9497069167/2500000000) (13518383427/1000000000) hT hI15 (by norm_num)
  have e3 := icmul (974541723/1000000000) (2830299867/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (23126663241/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (37386041649/2500000000) := iadd (23126663241/5000000000) (37386041649/2500000000) (iadd (9126977313/2500000000) (135392667261/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2854050877/2500000000) (80926752061/10000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-1236437509/5000000000) (-290097569/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (-1004543187/400000000) (-500581383/250000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (183744939/200000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (54256603377/5000000000) := isub (183744939/200000000) (54256603377/5000000000) (isub (-1083600837/1000000000) (83399627079/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-88446871/2500000000) (-8121181/400000000) hM hr15 (by norm_num)
  have u2 := imul_px (-34321892223/10000000000) (-27312971709/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-34675679707/10000000000) (-13758000617/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1329335819/1000000000) (773615297/400000000) hT hr15 (by norm_num)
  have v2 := imul_nx (26071947/625000000) (156959873/2500000000) hM hi15 (by norm_num)
  have hYI := isub (6332759349/5000000000) (18923231273/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-53825/128) (-4188452758789/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2619/512) (123/16) hT h2s (by norm_num)
  have g1 := imul_py (-198360534299/5000000000) (-5442429291/200000000) hw hr15 (by norm_num)
  have g2 := imul_px (-804419349/625000000) (-6828242927/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-204795889091/5000000000) (-278949707477/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3323339547/10000000000) (725264341/1000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (279554863283/5000000000) (176007607553/2500000000) hw hi15 (by norm_num)
  have hZI := isub (-140141418133/2000000000) (-137964270789/2500000000) g3 g4 (by norm_num)
  have hPR2 : (2886790861/500000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (165332285853/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-2083592929/5000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (99114574721/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2886790861/500000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 15 σ t (5/8) (11/16) (41/2) (771975/4194304) (2886790861/500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1307/64) ≤ t) (h4 : t ≤ (41/2)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1307/64) ≤ t ∧ t ≤ (41/2) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (452971682495315649/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (14209517201497097/1000000000000000) := imul_nn (452971682495315649/32000000000000000) (14209517201497097/1000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (416545/262144) (430815/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1655/1024) (7135/262144) (by norm_num) hx2
  have hc2r : (-181472007/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90961917/5000000000) := cos_encl2 _ (1655/1024) (isub (-181472007/2500000000) (-90961917/5000000000) (imul_py (-113497503/2500000000) (-9076437/200000000) pt84.1 hd2.1 (by norm_num)) (imul_px (-8496813/312500000) (8496813/312500000) pt84.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1246704057/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10002045977/10000000000) := sin_encl2 _ (1655/1024) (iadd (1246704057/1250000000) (10002045977/10000000000) (imul_nn (1997197819/2000000000) (4994844669/5000000000) pt84.2 hd2.1 (by norm_num)) (imul_nx (-12356639/10000000000) (12356639/10000000000) pt84.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-181472007/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-90961917/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1246704057/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (10002045977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-450724973/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-108172533/10000000000) := imul_px (-450724973/10000000000) (-108172533/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5930355961/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (6210561031/10000000000) := imul_nn (5930355961/10000000000) (6210561031/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (9549275027/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (9891827467/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5930355961/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (6210561031/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (717943130644000823/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (45043103835428959/2000000000000000) := imul_nn (717943130644000823/32000000000000000) (45043103835428959/2000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3759997/1048576) (3850371/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (929/256) (45187/1048576) (by norm_num) hx3
  have hc3r : (-2259431871/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-539121709/625000000) := cos_encl2 _ (929/256) (isub (-2259431871/2500000000) (-539121709/625000000) (imul_py (-2208984911/2500000000) (-551733449/625000000) pt85.1 hd3.1 (by norm_num)) (imul_nx (-630587/31250000) (630587/31250000) pt85.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-202532483/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4297417847/10000000000) := sin_encl2 _ (929/256) (iadd (-202532483/400000000) (-4297417847/10000000000) (imul_py (-4682538907/10000000000) (-935638203/2000000000) pt85.2 hd3.1 (by norm_num)) (imul_nx (-23798323/625000000) (23798323/625000000) pt85.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2259431871/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-539121709/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-202532483/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4297417847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-530821547/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3784127181/10000000000) := imul_px (-530821547/1250000000) (-3784127181/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-594776763/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1885239387/10000000000) := imul_px (-594776763/2500000000) (-1885239387/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (5302702651/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3053850143/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3551248909/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1081330411/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (905943364991239053/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (2841903440297599/100000000000000) := imul_nn (905943364991239053/32000000000000000) (2841903440297599/100000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1665961/524288) (1722967/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (6619/2048) (28503/524288) (by norm_num) hx4
  have hc4r : (-625516721/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4947727757/5000000000) := cos_encl2 _ (6619/2048) (isub (-625516721/625000000) (-4947727757/5000000000) (imul_py (-62245127/62500000) (-994450273/1000000000) pt86.1 hd4.1 (by norm_num)) (imul_nx (-3065451/625000000) (3065451/625000000) pt86.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1443615631/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-44926653/1250000000) := sin_encl2 _ (6619/2048) (iadd (-1443615631/10000000000) (-44926653/1250000000) (imul_py (-902181043/10000000000) (-225211953/2500000000) pt86.2 hd4.1 (by norm_num)) (imul_nx (-135358647/2500000000) (135358647/2500000000) pt86.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-625516721/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4947727757/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1443615631/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-44926653/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-964679101/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1749285157/5000000000) := imul_px (-964679101/2500000000) (-1749285157/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-556590169/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-31767927/2500000000) := imul_px (-556590169/10000000000) (-31767927/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1443986247/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (652282493/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (149732937/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (262390621/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (2103535351550149269/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (6598695440983459/200000000000000) := imul_nn (2103535351550149269/64000000000000000) (6598695440983459/200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1522259/1048576) (1654189/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1551/1024) (65965/1048576) (by norm_num) hx5
  have hc5r : (-68026431/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (594641907/5000000000) := cos_encl2 _ (1551/1024) (isub (-68026431/10000000000) (594641907/5000000000) (imul_nn (560073461/10000000000) (280591961/5000000000) pt87.1 hd5.1 (by norm_num)) (imul_px (-157024973/2500000000) (157024973/2500000000) pt87.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (4964590507/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2003908961/2000000000) := sin_encl2 _ (1551/1024) (iadd (4964590507/5000000000) (2003908961/2000000000) (imul_nn (1992896921/2000000000) (4992120607/5000000000) pt87.2 hd5.1 (by norm_num)) (imul_px (-35303591/10000000000) (35303591/10000000000) pt87.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-68026431/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (594641907/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (4964590507/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2003908961/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-22497593/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (196659019/5000000000) := imul_px (-22497593/10000000000) (196659019/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2969516029/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (51775747/156250000) := imul_nn (2969516029/10000000000) (51775747/156250000) hp5 hs5 (by norm_num)
  have hS5 : (710744327/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (300244801/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5964174769/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (469493609/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (2341829626279847147/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (14692427647677349/400000000000000) := imul_nn (2341829626279847147/64000000000000000) (14692427647677349/400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (2713235/524288) (2786669/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (5371/1024) (36717/524288) (by norm_num) hx6
  have hc6r : (278945323/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1136425537/2000000000) := cos_encl2 _ (5371/1024) (isub (278945323/625000000) (1136425537/2000000000) (imul_nn (5066399119/10000000000) (2539426867/5000000000) pt88.1 hd6.1 (by norm_num)) (imul_nx (-603273951/10000000000) (603273951/10000000000) pt88.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8969929509/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1647487889/2000000000) := sin_encl2 _ (5371/1024) (iadd (-8969929509/10000000000) (-1647487889/2000000000) (imul_py (-1076780827/1250000000) (-4296561169/5000000000) pt88.2 hd6.1 (by norm_num)) (imul_px (-355682893/10000000000) (355682893/10000000000) pt88.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (278945323/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1136425537/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8969929509/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1647487889/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1164194017/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1657800457/10000000000) := imul_nn (1164194017/10000000000) (1657800457/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2617039613/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-429742719/2000000000) := imul_px (-2617039613/10000000000) (-429742719/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2585682671/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4660248467/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (836783789/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5363184149/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (2543304564814073353/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (19945579027826091/500000000000000) := imul_nn (2543304564814073353/64000000000000000) (19945579027826091/500000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2139113/1048576) (2298903/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2167/1024) (79895/1048576) (by norm_num) hx7
  have hc7r : (-291955807/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2260638507/5000000000) := cos_encl2 _ (2167/1024) (isub (-291955807/500000000) (-2260638507/5000000000) (imul_py (-5187725909/10000000000) (-1034533449/2000000000) pt89.1 hd7.1 (by norm_num)) (imul_px (-651390231/10000000000) (651390231/10000000000) pt89.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8129034203/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2236098839/2500000000) := sin_encl2 _ (2167/1024) (iadd (8129034203/10000000000) (2236098839/2500000000) (imul_nn (8524306803/10000000000) (2137280689/2500000000) pt89.2 hd7.1 (by norm_num)) (imul_nx (-1976363/50000000) (1976363/50000000) pt89.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-291955807/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2260638507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8129034203/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2236098839/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1532295281/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1050599793/10000000000) := imul_px (-1532295281/10000000000) (-1050599793/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1888926873/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (293397461/1250000000) := imul_nn (1888926873/10000000000) (293397461/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (105338739/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1804824337/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5236062029/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (7710363837/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (2717830094974323607/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (85257103208909807/2000000000000000) := imul_nn (2717830094974323607/64000000000000000) (85257103208909807/2000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (4998395/1048576) (5168901/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (9929/2048) (85253/1048576) (by norm_num) hx8
  have hc8r : (135840209/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1079472501/5000000000) := cos_encl2 _ (9929/2048) (isub (135840209/2500000000) (1079472501/5000000000) (imul_nn (1348916349/10000000000) (1353389489/10000000000) pt90.1 hd8.1 (by norm_num)) (imul_nx (-805555513/10000000000) (805555513/10000000000) pt90.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-10018029019/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9765210871/10000000000) := sin_encl2 _ (9929/2048) (iadd (-10018029019/10000000000) (-9765210871/10000000000) (imul_py (-4953996793/5000000000) (-308601447/312500000) pt90.2 hd8.1 (by norm_num)) (imul_px (-110035433/10000000000) (110035433/10000000000) pt90.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (135840209/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (1079472501/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-10018029019/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9765210871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (114227473/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (129213389/2500000000) := imul_nn (114227473/10000000000) (129213389/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1199162997/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-128305089/625000000) := imul_px (-1199162997/5000000000) (-128305089/625000000) hp8 hs8 (by norm_num)
  have hS8 : (1167614863/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (412650223/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (567547207/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5657482413/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (717943130644304047/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (90086207670821551/2000000000000000) := imul_nn (717943130644304047/16000000000000000) (90086207670821551/2000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (466167/524288) (556297/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1997/2048) (45065/524288) (by norm_num) hx9
  have hc9r : (4878649573/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6322367703/10000000000) := cos_encl2 _ (1997/2048) (isub (4878649573/10000000000) (6322367703/10000000000) (imul_nn (5590145069/10000000000) (5610872207/10000000000) pt91.1 hd9.1 (by norm_num)) (imul_px (-88936937/1250000000) (88936937/1250000000) pt91.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (776470803/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4379923753/5000000000) := sin_encl2 _ (1997/2048) (iadd (776470803/1000000000) (4379923753/5000000000) (imul_nn (4123494339/5000000000) (4138783429/5000000000) pt91.2 hd9.1 (by norm_num)) (imul_px (-60285081/1250000000) (60285081/1250000000) pt91.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4878649573/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6322367703/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (776470803/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4379923753/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (187779151/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (348962167/2500000000) := imul_nn (187779151/2000000000) (348962167/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (186789687/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1933994043/10000000000) := imul_nn (186789687/1250000000) (1933994043/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1053255309/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2761175449/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (4332053531/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (948934557/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (300947871654199477/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (47202994406396229/1000000000000000) := imul_nn (300947871654199477/6400000000000000) (47202994406396229/1000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (99641/32768) (105543/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (1603/512) (2951/32768) (by norm_num) hx10
  have hc10r : (-5004544957/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2487302187/2500000000) := cos_encl2 _ (1603/512) (isub (-5004544957/5000000000) (-2487302187/2500000000) (imul_py (-999942399/1000000000) (-622429667/625000000) pt92.1 hd10.1 (by norm_num)) (imul_px (-2416481/2500000000) (2416481/2500000000) pt92.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-99203297/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1007852583/10000000000) := sin_encl2 _ (1603/512) (iadd (-99203297/1250000000) (1007852583/10000000000) (imul_nn (106895481/10000000000) (53665363/5000000000) pt92.2 hd10.1 (by norm_num)) (imul_nx (-900521857/10000000000) (900521857/10000000000) pt92.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-5004544957/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2487302187/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-99203297/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1007852583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1027696639/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1769245659/10000000000) := imul_px (-1027696639/5000000000) (-1769245659/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-162973291/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (206965213/10000000000) := imul_px (-162973291/10000000000) (206965213/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2555867/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3753105239/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (52113503/125000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7798441669/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (1567024560773123119/32000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (98313706184769783/2000000000000000) := imul_nn (1567024560773123119/32000000000000000) (98313706184769783/2000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (2614737/524288) (2713135/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (5203/1024) (49199/524288) (by norm_num) hx11
  have hc11r : (2712499529/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4479055801/10000000000) := cos_encl2 _ (5203/1024) (isub (2712499529/10000000000) (4479055801/10000000000) (imul_nn (3587844203/10000000000) (3603711127/10000000000) pt93.1 hd11.1 (by norm_num)) (imul_nx (-437672337/5000000000) (437672337/5000000000) pt93.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-483313057/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2237212043/2500000000) := sin_encl2 _ (5203/1024) (iadd (-483313057/500000000) (-2237212043/2500000000) (imul_py (-1865618033/2000000000) (-9287019147/10000000000) pt93.2 hd11.1 (by norm_num)) (imul_px (-13526839/400000000) (13526839/400000000) pt93.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (2712499529/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (4479055801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-483313057/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2237212043/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (449081117/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (861448539/10000000000) := imul_nn (449081117/10000000000) (861448539/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-464773543/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-14815703/100000000) := imul_px (-464773543/2500000000) (-14815703/100000000) hp11 hs11 (by norm_num)
  have hS11 : (500198457/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2307276889/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (577496517/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6316871369/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp95 rp96 h1 h2
  have hx12r : (3247772991271691341/64000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (101881172641344613/2000000000000000) := imul_nn (3247772991271691341/64000000000000000) (101881172641344613/2000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (63041/131072) (88511/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (37/64) (12735/131072) (by norm_num) hx12
  have hc12r : (1951105017/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (890582439/1000000000) := cos_encl2 _ (37/64) (isub (1951105017/2500000000) (890582439/1000000000) (imul_nn (8335357219/10000000000) (8374887239/10000000000) pt94.1 hd12.1 (by norm_num)) (imul_px (-530937151/10000000000) (530937151/10000000000) pt94.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (925009233/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (6278252957/10000000000) := sin_encl2 _ (37/64) (iadd (925009233/2000000000) (6278252957/10000000000) (imul_nn (1359688263/2500000000) (546454607/1000000000) pt94.2 hd12.1 (by norm_num)) (imul_px (-813706887/10000000000) (813706887/10000000000) pt94.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (1951105017/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (890582439/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (925009233/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (6278252957/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (48418823/400000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (50418207/312500000) := imul_nn (48418823/400000000) (50418207/312500000) hp12 hc12 (by norm_num)
  have hi12 : (717347637/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1137370757/10000000000) := imul_nn (717347637/10000000000) (1137370757/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (213833629/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3113968201/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (605466741/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3727121063/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2450541/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2876631/16777216) := rpow_mid 13 (by norm_num) rp98 rp99 h1 h2
  have hx13r : (3352388810201002893/64000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (10516292365595963/200000000000000) := imul_nn (3352388810201002893/64000000000000000) (10516292365595963/200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2218353/1048576) (2428559/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2269/1024) (105103/1048576) (by norm_num) hx13
  have hc13r : (-3406565757/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1295254711/2500000000) := cos_encl2 _ (2269/1024) (isub (-3406565757/5000000000) (-1295254711/2500000000) (imul_py (-3006088027/5000000000) (-186936697/312500000) pt97.1 hd13.1 (by norm_num)) (imul_px (-40047773/500000000) (40047773/500000000) pt97.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (7348087321/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (268546191/312500000) := sin_encl2 _ (2269/1024) (iadd (7348087321/10000000000) (268546191/312500000) (imul_nn (7950711967/10000000000) (3995426733/5000000000) pt97.2 hd13.1 (by norm_num)) (imul_nx (-301312323/5000000000) (301312323/5000000000) pt97.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3406565757/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1295254711/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (7348087321/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (268546191/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-584091703/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-756758397/10000000000) := imul_px (-584091703/5000000000) (-756758397/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (268322069/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (736721323/5000000000) := imul_nn (268322069/2500000000) (736721323/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (271242813/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1094235601/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4100621981/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2231921193/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2318053/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (683435/4194304) := rpow_mid 14 (by norm_num) rp101 rp102 h1 h2
  have hx14r : (43115599122573953/800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (13525168814282779/250000000000000) := imul_nn (43115599122573953/800000000000000) (13525168814282779/250000000000000) hT hL14 (by norm_num)
  have hx14 := ared 8 (3804929/1048576) (4021503/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (7643/2048) (108287/1048576) (by norm_num) hx14
  have hc14r : (-1776471793/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1501633/1953125) := cos_encl2 _ (7643/2048) (isub (-1776471793/2000000000) (-1501633/1953125) (imul_py (-166150189/200000000) (-330528419/400000000) pt100.1 hd14.1 (by norm_num)) (imul_nx (-114969903/2000000000) (114969903/2000000000) pt100.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-6424363827/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2339419749/5000000000) := sin_encl2 _ (7643/2048) (iadd (-6424363827/10000000000) (-2339419749/5000000000) (imul_py (-5566442917/10000000000) (-692095051/1250000000) pt100.2 hd14.1 (by norm_num)) (imul_nx (-85792091/1000000000) (85792091/1000000000) pt100.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-1776471793/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1501633/1953125) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-6424363827/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2339419749/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-1447323561/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1062275659/10000000000) := imul_px (-1447323561/10000000000) (-1062275659/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1046808981/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-646459933/10000000000) := imul_px (-1046808981/10000000000) (-646459933/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-180967587/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (2204451173/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (3053813/10000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8281224839/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2201157/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2607099/16777216) := rpow_mid 15 (by norm_num) rp104 rp105 h1 h2
  have hx15r : (3539421612839361197/64000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (433711165020419/7812500000000) := imul_nn (3539421612839361197/64000000000000000) (433711165020419/7812500000000) hT hL15 (by norm_num)
  have hx15 := ared 8 (330141/65536) (344035/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (5267/1024) (6947/65536) (by norm_num) hx15
  have hc15r : (798201767/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (5142314509/10000000000) := cos_encl2 _ (5267/1024) (isub (798201767/2500000000) (5142314509/10000000000) (imul_nn (4155820509/10000000000) (1044825267/2500000000) pt103.1 hd15.1 (by norm_num)) (imul_nx (-963013441/10000000000) (963013441/10000000000) pt103.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-4763904739/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2147683279/2500000000) := sin_encl2 _ (5267/1024) (iadd (-4763904739/5000000000) (-2147683279/2500000000) (imul_py (-908479183/1000000000) (-2258437691/2500000000) pt103.2 hd15.1 (by norm_num)) (imul_px (-27688603/625000000) (27688603/625000000) pt103.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (798201767/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5142314509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-4763904739/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2147683279/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (52361709/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (399545521/5000000000) := imul_nn (52361709/1250000000) (399545521/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1480575953/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1127097149/10000000000) := imul_px (-1480575953/10000000000) (-1127097149/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-485944263/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1301998347/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (1573237047/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (715412769/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (-813748967/5000000000) (151857583/10000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (32128450319/10000000000) (29331923529/2000000000) hT hI15 (by norm_num)
  have e3 := icmul (157085127/250000000) (1198636563/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (7356871493/2000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (79398920429/5000000000) := iadd (7356871493/2000000000) (79398920429/5000000000) (iadd (6100190477/2000000000) (36702868807/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-622616087/625000000) (53381932227/5000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-279458113/1250000000) (-393309261/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-4441727859/2000000000) (-3381291447/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (458619319/625000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (131208168653/10000000000) := isub (458619319/625000000) (131208168653/10000000000) (isub (-9568548131/10000000000) (54499764679/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-249715951/10000000000) (-52361709/5000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-30351807037/10000000000) (-23017437089/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-7650380747/2500000000) (-23122160507/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (8554594207/10000000000) (16381366361/10000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (281774287/10000000000) (231339993/5000000000) hM hi15 (by norm_num)
  have hYI := isub (8091914221/10000000000) (8049796037/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-26911/64) (-1043062133789/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (3921/512) (41/4) hT h2s (by norm_num)
  have g1 := imul_py (-84001324341/2500000000) (-87386425469/5000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-15175903519/10000000000) (-2157884727/2500000000) hwi hi15 (by norm_num)
  have hZ := iadd (-351181200883/10000000000) (-91702194923/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3207972827/10000000000) (8190683181/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (470252942889/10000000000) (311279527119/5000000000) hw hi15 (by norm_num)
  have hZI := isub (-619351081411/10000000000) (-115515564927/2500000000) g3 g4 (by norm_num)
  have hPR2 : (23197215523/5000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (43269922269/2500000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-166109051/400000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (12459519899/1000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (23197215523/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 15 σ t (11/16) (3/4) (41/2) (2607099/16777216) (23197215523/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (323/16) ≤ t) (h4 : t ≤ (1297/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (323/16) ≤ t ∧ t ≤ (1297/64) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp107 rp108 h1 h2
  have hx2r : (111943269660280761/8000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (449505946593700849/32000000000000000) := imul_nn (111943269660280761/8000000000000000) (449505946593700849/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1495829/1048576) (1552619/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2977/2048) (28395/1048576) (by norm_num) hx2
  have hc2r : (449891519/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1438089077/10000000000) := cos_encl2 _ (2977/2048) (isub (449891519/5000000000) (1438089077/10000000000) (imul_nn (1168721721/10000000000) (584575197/5000000000) pt106.1 hd2.1 (by norm_num)) (imul_px (-268938683/10000000000) (268938683/10000000000) pt106.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4948058861/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9963079307/10000000000) := sin_encl2 _ (2977/2048) (iadd (4948058861/5000000000) (9963079307/10000000000) (imul_nn (9927777827/10000000000) (4965709601/5000000000) pt106.2 hd2.1 (by norm_num)) (imul_px (-6332021/2000000000) (6332021/2000000000) pt106.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (449891519/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1438089077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4948058861/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (9963079307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (19624401/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (106886639/1250000000) := imul_nn (19624401/400000000) (106886639/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (674486843/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (740510499/1250000000) := imul_nn (674486843/1250000000) (740510499/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (419624401/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1356886639/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (674486843/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (740510499/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp110 rp111 h1 h2
  have hx3r : (177425884619749247/8000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1424900138403691703/64000000000000000) := imul_nn (177425884619749247/8000000000000000) (1424900138403691703/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3490343/1048576) (3580377/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (6905/2048) (45017/1048576) (by norm_num) hx3
  have hc3r : (-9834558027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-962984537/1000000000) := cos_encl2 _ (6905/2048) (isub (-9834558027/10000000000) (-962984537/1000000000) (imul_py (-9736688167/10000000000) (-972771523/1000000000) pt109.1 hd3.1 (by norm_num)) (imul_nx (-4893493/500000000) (4893493/500000000) pt109.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2697682991/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-74382391/400000000) := sin_encl2 _ (6905/2048) (iadd (-2697682991/10000000000) (-74382391/400000000) (imul_py (-227967181/1000000000) (-569392739/2500000000) pt109.2 hd3.1 (by norm_num)) (imul_nx (-418011181/10000000000) (418011181/10000000000) pt109.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9834558027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-962984537/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2697682991/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-74382391/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2157168491/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1841230051/5000000000) := imul_px (-2157168491/5000000000) (-1841230051/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-118345059/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-355548527/5000000000) := imul_px (-118345059/1000000000) (-355548527/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (6176273043/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (717263301/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2106222077/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2606493469/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp113 rp114 h1 h2
  have hx4r : (223886539320711717/8000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (89901189318682583/3200000000000000) := imul_nn (223886539320711717/8000000000000000) (89901189318682583/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1495829/524288) (1552619/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2977/1024) (28395/524288) (by norm_num) hx4
  have hc4r : (-9852389379/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9586580433/10000000000) := cos_encl2 _ (2977/1024) (isub (-9852389379/10000000000) (-9586580433/10000000000) (imul_py (-75989199/78125000) (-485617617/500000000) pt112.1 hd4.1 (by norm_num)) (imul_px (-125771907/10000000000) (125771907/10000000000) pt112.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (358414641/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2849050009/10000000000) := sin_encl2 _ (2977/1024) (iadd (358414641/2000000000) (2849050009/10000000000) (imul_nn (2318858681/10000000000) (2322264533/10000000000) pt112.2 hd4.1 (by norm_num)) (imul_nx (-131696369/2500000000) (131696369/2500000000) pt112.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-9852389379/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9586580433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (358414641/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2849050009/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-3483347079/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-2850106181/10000000000) := imul_px (-3483347079/10000000000) (-2850106181/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (6659829/125000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (503645849/5000000000) := imul_nn (6659829/125000000) (503645849/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (673231491/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4322526829/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2372615237/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1555069659/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp116 rp117 h1 h2
  have hx5r : (519848445715912941/16000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (208744097242818203/6400000000000000) := imul_nn (519848445715912941/16000000000000000) (208744097242818203/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1126797/1048576) (1259123/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1165/1024) (66163/1048576) (by norm_num) hx5
  have hc5r : (1807900061/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2384797723/5000000000) := cos_encl2 _ (1165/1024) (isub (1807900061/5000000000) (2384797723/5000000000) (imul_nn (2094260237/5000000000) (2098437547/5000000000) pt115.1 hd5.1 (by norm_num)) (imul_px (-17897511/312500000) (17897511/312500000) pt115.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (274806363/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9341500821/10000000000) := sin_encl2 _ (1165/1024) (iadd (274806363/312500000) (9341500821/10000000000) (imul_nn (9058617847/10000000000) (907668659/1000000000) pt115.2 hd5.1 (by norm_num)) (imul_px (-264814231/10000000000) (264814231/10000000000) pt115.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1807900061/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2384797723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (274806363/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9341500821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (88431177/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (285288469/2000000000) := imul_nn (88431177/1000000000) (285288469/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (2150689691/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (349220193/1250000000) := imul_nn (2150689691/10000000000) (349220193/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (1788618867/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2874484587/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1379184033/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (450702009/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp119 rp120 h1 h2
  have hx6r : (578738308560360083/16000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (464782406317988333/12800000000000000) := imul_nn (578738308560360083/16000000000000000) (464782406317988333/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (4986173/1048576) (5132995/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (4941/1024) (73411/1048576) (by norm_num) hx6
  have hc6r : (17090463/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (910662221/5000000000) := cos_encl2 _ (4941/1024) (isub (17090463/400000000) (910662221/5000000000) (imul_nn (561456829/5000000000) (1125672359/10000000000) pt118.1 hd6.1 (by norm_num)) (imul_nx (-695652083/10000000000) (695652083/10000000000) pt118.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-312976551/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9833281203/10000000000) := sin_encl2 _ (4941/1024) (iadd (-312976551/312500000) (-9833281203/10000000000) (imul_py (-9936441101/10000000000) (-4956044867/5000000000) pt118.2 hd6.1 (by norm_num)) (imul_px (-78808531/10000000000) (78808531/10000000000) pt118.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (17090463/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (910662221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-312976551/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9833281203/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (44543171/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (475088053/10000000000) := imul_nn (44543171/5000000000) (475088053/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-522490703/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-256286519/1250000000) := imul_px (-522490703/2000000000) (-256286519/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (916581019/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6224057227/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (85669333/200000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1740937007/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp122 rp123 h1 h2
  have hx7r : (628528978144564417/16000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (630961365831474147/16000000000000000) := imul_nn (628528978144564417/16000000000000000) (630961365831474147/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (830443/524288) (910357/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (425/256) (39957/524288) (by norm_num) hx7
  have hc7r : (-51609029/312500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-130740287/10000000000) := cos_encl2 _ (425/256) (isub (-51609029/312500000) (-130740287/10000000000) (imul_py (-446205223/5000000000) (-889818769/10000000000) pt121.1 hd7.1 (by norm_num)) (imul_px (-379539241/5000000000) (379539241/5000000000) pt121.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9863162841/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1253514113/1250000000) := sin_encl2 _ (425/256) (iadd (9863162841/10000000000) (1253514113/1250000000) (imul_nn (9931175163/10000000000) (4980050291/5000000000) pt121.2 hd7.1 (by norm_num)) (imul_nx (-34006161/5000000000) (34006161/5000000000) pt121.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-51609029/312500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-130740287/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9863162841/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1253514113/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-383753561/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-595509/250000000) := imul_px (-383753561/10000000000) (-595509/250000000) hp7 hc7 (by norm_num)
  have hi7 : (56157157/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1165107427/5000000000) := imul_nn (56157157/312500000) (1165107427/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (656514103/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6200236867/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3040247837/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4646981441/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp125 rp126 h1 h2
  have hx8r : (671659617962285023/16000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2697035679559902919/64000000000000000) := imul_nn (671659617962285023/16000000000000000) (2697035679559902919/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (4487487/1048576) (4657857/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8931/2048) (85185/1048576) (by norm_num) hx8
  have hc8r : (-4206228289/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-106778431/400000000) := cos_encl2 _ (8931/2048) (isub (-4206228289/10000000000) (-106778431/400000000) (imul_py (-1721763061/5000000000) (-1716081471/5000000000) pt124.1 hd8.1 (by norm_num)) (imul_nx (-762702167/10000000000) (762702167/10000000000) pt124.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-9668151651/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9077675671/10000000000) := sin_encl2 _ (8931/2048) (iadd (-9668151651/10000000000) (-9077675671/10000000000) (imul_py (-146693811/156250000) (-4678711709/5000000000) pt124.2 hd8.1 (by norm_num)) (imul_nx (-279747747/10000000000) (279747747/10000000000) pt124.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4206228289/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-106778431/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-9668151651/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9077675671/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-35370051/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-216366183/5000000000) := imul_px (-35370051/400000000) (-216366183/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-508120033/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-735767333/5000000000) := imul_px (-508120033/2500000000) (-735767333/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (59957981/250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5767504501/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2024007771/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (977803527/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-720938063/5000000000) (-59957981/2000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (40859656877/5000000000) (31705279363/2000000000) hT hI8 (by norm_num)
  have e3 := icmul (-35370051/50000000) (-216366183/625000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (18300856857/2500000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (77382373991/5000000000) := iadd (18300856857/2500000000) (77382373991/5000000000) (iadd (20069359407/2500000000) (15822660691/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (48416069657/10000000000) (29220520851/2500000000) hT hS8 (by norm_num)
  have f2 := imul_py (-977803527/5000000000) (-253000971/5000000000) hM hI8 (by norm_num)
  have f3 := icmul (-508120033/312500000) (-735767333/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (60694348927/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (67548765757/5000000000) := isub (60694348927/10000000000) (67548765757/5000000000) (isub (48922071599/10000000000) (59418845229/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (10818309/2000000000) (221062819/10000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-2574342511/625000000) (-29706606069/10000000000) hT hi8 (by norm_num)
  have hY := iadd (-41135388631/10000000000) (-117942173/40000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3583980949/2000000000) (-4367892319/5000000000) hT hr8 (by norm_num)
  have v2 := imul_nx (183941833/10000000000) (508120033/10000000000) hM hi8 (by norm_num)
  have hYI := isub (-9214012389/5000000000) (-8919726471/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-7/32) (-3/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4109143066407/10000000000) (-104353/256) hm hsq (by norm_num)
  have hwi := imul_nn (323/32) (3891/256) hT h2s (by norm_num)
  have g1 := imul_nx (176394221051/10000000000) (363351499563/10000000000) hw hr8 (by norm_num)
  have g2 := imul_px (-7723027533/2500000000) (-7426651517/5000000000) hwi hi8 (by norm_num)
  have hZ := iadd (145502110919/10000000000) (348498196529/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-13439928559/10000000000) (-4367892319/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (59984006641/1000000000) (417587582101/5000000000) hw hi8 (by norm_num)
  have hZI := isub (-848615092761/10000000000) (-604207958729/10000000000) g3 g4 (by norm_num)
  have hPR2 : (89461846041/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (89481315923/5000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (14078617903/2500000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (138017711/10000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (89461846041/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (14078617903/2500000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (3/4) (7/8) (1297/64) (1763489/8388608) (89461846041/10000000000) (14078617903/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (1297/64) ≤ t) (h4 : t ≤ (651/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1297/64) ≤ t ∧ t ≤ (651/32) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp107 rp108 h1 h2
  have hx2r : (449505946592520579/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (225619407272551467/16000000000000000) := imul_nn (449505946592520579/32000000000000000) (225619407272551467/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (776307/524288) (804749/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (193/128) (14221/524288) (by norm_num) hx2
  have hc2r : (179242081/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (900128147/10000000000) := cos_encl2 _ (193/128) (isub (179242081/5000000000) (900128147/10000000000) (imul_nn (314595191/5000000000) (629421927/10000000000) pt127.1 hd2.1 (by norm_num)) (imul_px (-13535311/500000000) (13535311/500000000) pt127.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4979713837/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (249931111/250000000) := sin_encl2 _ (193/128) (iadd (4979713837/5000000000) (249931111/250000000) (imul_nn (997650037/1000000000) (311880367/312500000) pt127.2 hd2.1 (by norm_num)) (imul_px (-2134087/1250000000) (2134087/1250000000) pt127.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (179242081/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (900128147/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4979713837/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (249931111/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (195464813/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (535219543/10000000000) := imul_nn (195464813/10000000000) (535219543/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5430414729/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1486099677/2500000000) := imul_nn (5430414729/10000000000) (1486099677/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (10195464813/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (10535219543/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5430414729/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1486099677/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp110 rp111 h1 h2
  have hx3r : (712450069200664933/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (715196599923518349/32000000000000000) := imul_nn (712450069200664933/32000000000000000) (715196599923518349/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3580369/1048576) (3670575/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (7081/2048) (45103/1048576) (by norm_num) hx3
  have hc3r : (-9638730229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9362652939/10000000000) := cos_encl2 _ (7081/2048) (isub (-9638730229/10000000000) (-9362652939/10000000000) (imul_py (-4752544043/5000000000) (-4748147541/5000000000) pt128.1 hd3.1 (by norm_num)) (imul_nx (-133642143/10000000000) (133642143/10000000000) pt128.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1757911949/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2695254087/10000000000) := sin_encl2 _ (7081/2048) (iadd (-1757911949/5000000000) (-2695254087/10000000000) (imul_py (-31069761/100000000) (-620820377/2000000000) pt128.2 hd3.1 (by norm_num)) (imul_nx (-204423899/5000000000) (204423899/5000000000) pt128.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9638730229/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9362652939/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1757911949/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2695254087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-66069203/156250000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-895071379/2500000000) := imul_px (-66069203/156250000) (-895071379/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-1542362049/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1030667187/10000000000) := imul_px (-1542362049/10000000000) (-1030667187/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (5967035821/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6954934027/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (97201317/250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4913731521/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp113 rp114 h1 h2
  have hx4r : (899011893185644263/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (45123881454481389/1600000000000000) := imul_nn (899011893185644263/32000000000000000) (45123881454481389/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (3105229/1048576) (3218995/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (193/64) (56883/1048576) (by norm_num) hx4
  have hc4r : (-4994459891/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-983801387/1000000000) := cos_encl2 _ (193/64) (isub (-4994459891/5000000000) (-983801387/1000000000) (imul_py (-1240095701/1250000000) (-2476542011/2500000000) pt129.1 hd4.1 (by norm_num)) (imul_px (-34077087/5000000000) (34077087/5000000000) pt129.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (71631891/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (448632013/2500000000) := sin_encl2 _ (193/64) (iadd (71631891/1000000000) (448632013/2500000000) (imul_nn (156812397/1250000000) (628173893/5000000000) pt129.2 hd4.1 (by norm_num)) (imul_nx (-269090133/5000000000) (269090133/5000000000) pt129.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4994459891/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-983801387/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (71631891/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (448632013/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1765808943/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-731214439/2500000000) := imul_px (-1765808943/5000000000) (-731214439/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (212962793/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (317230867/5000000000) := imul_nn (212962793/10000000000) (317230867/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (487083587/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4030076271/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (4101015473/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1109638651/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp116 rp117 h1 h2
  have hx5r : (2087440972425817599/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (104774408099517849/3200000000000000) := imul_nn (2087440972425817599/64000000000000000) (104774408099517849/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1258589/1048576) (1390499/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2587/2048) (65955/1048576) (by norm_num) hx5
  have hc5r : (1211191531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3627313219/10000000000) := cos_encl2 _ (2587/2048) (isub (1211191531/5000000000) (3627313219/10000000000) (imul_nn (755463333/2500000000) (3027842949/10000000000) pt130.1 hd5.1 (by norm_num)) (imul_px (-59947027/1000000000) (59947027/1000000000) pt130.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9321287823/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9721041199/10000000000) := sin_encl2 _ (2587/2048) (iadd (9321287823/10000000000) (9721041199/10000000000) (imul_nn (4755868951/5000000000) (119132389/125000000) pt130.2 hd5.1 (by norm_num)) (imul_px (-190450079/10000000000) (190450079/10000000000) pt130.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1211191531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3627313219/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9321287823/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9721041199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (296219617/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (216964027/2000000000) := imul_nn (296219617/5000000000) (216964027/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (569923963/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2907270639/10000000000) := imul_nn (569923963/2500000000) (2907270639/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3027857169/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2557448203/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (255228453/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4227731947/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp119 rp120 h1 h2
  have hx6r : (2323912031587575937/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (233287082893608639/6400000000000000) := imul_nn (2323912031587575937/64000000000000000) (233287082893608639/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (641623/131072) (660009/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (10169/2048) (9193/131072) (by norm_num) hx6
  have hc6r : (1817336449/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (636319427/2000000000) := cos_encl2 _ (10169/2048) (isub (1817336449/10000000000) (636319427/2000000000) (imul_nn (2496389161/10000000000) (2502544423/10000000000) pt131.1 hd6.1 (by norm_num)) (imul_nx (-84881589/1250000000) (84881589/1250000000) pt131.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9857322061/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9482466653/10000000000) := sin_encl2 _ (10169/2048) (iadd (-9857322061/10000000000) (-9482466653/10000000000) (imul_py (-4840900521/5000000000) (-1207248459/1250000000) pt131.2 hd6.1 (by norm_num)) (imul_px (-175521019/10000000000) (175521019/10000000000) pt131.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1817336449/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (636319427/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9857322061/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9482466653/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (11841389/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (829911877/10000000000) := imul_nn (11841389/312500000) (829911877/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-642814623/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1977145427/10000000000) := imul_px (-642814623/2500000000) (-1977145427/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3406781617/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5944808283/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3809452833/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (6478318467/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp122 rp123 h1 h2
  have hx7r : (2523845463323529563/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (316696876758897201/8000000000000000) := imul_nn (2523845463323529563/64000000000000000) (316696876758897201/8000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1820295/1048576) (1979769/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3711/2048) (79737/1048576) (by norm_num) hx7
  have hc7r : (-390905703/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1643507741/10000000000) := cos_encl2 _ (3711/2048) (isub (-390905703/1250000000) (-1643507741/10000000000) (imul_py (-238883007/1000000000) (-476384659/2000000000) pt132.1 hd7.1 (by norm_num)) (imul_px (-369207777/5000000000) (369207777/5000000000) pt132.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9500753727/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9892137671/10000000000) := sin_encl2 _ (3711/2048) (iadd (9500753727/10000000000) (9892137671/10000000000) (imul_nn (9682407841/10000000000) (9710483557/10000000000) pt132.2 hd7.1 (by norm_num)) (imul_nx (-90827057/5000000000) (90827057/5000000000) pt132.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-390905703/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1643507741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9500753727/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9892137671/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-726672533/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-299440571/10000000000) := imul_px (-726672533/10000000000) (-299440571/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (865499763/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (229861853/1000000000) := imul_nn (865499763/5000000000) (229861853/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (670027271/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (176417741/312500000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5540452359/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (8776936997/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp125 rp126 h1 h2
  have hx8r : (2697035679557534597/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1353716443634153277/32000000000000000) := imul_nn (2697035679557534597/64000000000000000) (1353716443634153277/32000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (1164461/262144) (1207123/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (579/128) (21331/262144) (by norm_num) hx8
  have hc8r : (-1338760893/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1072842671/10000000000) := cos_encl2 _ (579/128) (isub (-1338760893/5000000000) (-1072842671/10000000000) (imul_py (-1878291407/10000000000) (-37441461/200000000) pt133.1 hd8.1 (by norm_num)) (imul_nx (-799230379/10000000000) (799230379/10000000000) pt133.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2493714051/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1204582617/1250000000) := sin_encl2 _ (579/128) (iadd (-2493714051/2500000000) (-1204582617/1250000000) (imul_py (-1227752147/1250000000) (-2447374991/2500000000) pt133.2 hd8.1 (by norm_num)) (imul_nx (-38209757/2500000000) (38209757/2500000000) pt133.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1338760893/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1072842671/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2493714051/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1204582617/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-281440033/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-17391293/1000000000) := imul_px (-281440033/5000000000) (-17391293/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2096956873/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1562148853/10000000000) := imul_px (-2096956873/10000000000) (-1562148853/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1058614509/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2735727391/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1721747743/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (450924259/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp135 rp136 h1 h2
  have hx9r : (712450069200965837/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1430393199846459261/32000000000000000) := imul_nn (712450069200965837/16000000000000000) (1430393199846459261/32000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (572341/1048576) (752715/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (647/1024) (90187/1048576) (by norm_num) hx9
  have hc9r : (1882901331/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8577437887/10000000000) := cos_encl2 _ (647/1024) (isub (1882901331/2500000000) (8577437887/10000000000) (imul_nn (8039598069/10000000000) (4034722571/5000000000) pt134.1 hd9.1 (by norm_num)) (imul_px (-101598549/2000000000) (101598549/2000000000) pt134.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (5190381427/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6600317637/10000000000) := sin_encl2 _ (647/1024) (iadd (5190381427/10000000000) (6600317637/10000000000) (imul_nn (5884426541/10000000000) (5906272523/10000000000) pt134.2 hd9.1 (by norm_num)) (imul_px (-347022557/5000000000) (347022557/5000000000) pt134.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1882901331/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (8577437887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (5190381427/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6600317637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (550674379/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (330145971/2000000000) := imul_nn (550674379/5000000000) (330145971/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (758990931/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1270232617/10000000000) := imul_nn (758990931/10000000000) (1270232617/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (201161111/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7122184637/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (4202486417/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (8485020761/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2237275/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp138 rp139 h1 h2
  have hx10r : (298645286561206367/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (749491447769852319/16000000000000000) := imul_nn (298645286561206367/6400000000000000) (749491447769852319/16000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2811257/1048576) (2999943/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (5675/2048) (94343/1048576) (by norm_num) hx10
  have hc10r : (-1929393867/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8957532309/10000000000) := cos_encl2 _ (5675/2048) (isub (-1929393867/2000000000) (-8957532309/10000000000) (imul_py (-1864222909/2000000000) (-9283387099/10000000000) pt137.1 hd10.1 (by norm_num)) (imul_px (-32585479/1000000000) (32585479/1000000000) pt137.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2768412639/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4460359509/10000000000) := sin_encl2 _ (5675/2048) (iadd (2768412639/10000000000) (4460359509/10000000000) (imul_nn (3607056581/10000000000) (3621715567/10000000000) pt137.2 hd10.1 (by norm_num)) (imul_nx (-419321971/5000000000) (419321971/5000000000) pt137.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-1929393867/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8957532309/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2768412639/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4460359509/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-428875493/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-298626171/2500000000) := imul_px (-428875493/2500000000) (-298626171/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (369173311/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (793177139/10000000000) := imul_nn (369173311/10000000000) (793177139/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (375768951/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5927679953/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (285728733/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (92781979/100000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1481919989/10000000000) (-7515379/400000000) hM hS10 (by norm_num)
  have e2 := imul_nn (3705901667/400000000) (188753338529/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (-428875493/250000000) (-298626171/250000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (37005300983/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (88310203607/5000000000) := iadd (37005300983/5000000000) (88310203607/5000000000) (iadd (45582810843/5000000000) (94282727027/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3046077059/1000000000) (30147809761/2500000000) hT hS10 (by norm_num)
  have f2 := imul_py (-92781979/400000000) (-285728733/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (369173311/1000000000) (793177139/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (11550228333/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (119219055409/10000000000) := isub (11550228333/5000000000) (119219055409/10000000000) (isub (3879028507/1250000000) (122910788519/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (29862617/2000000000) (428875493/10000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (187038197/250000000) (8068098711/5000000000) hT hi10 (by norm_num)
  have hY := iadd (1526168193/2000000000) (3313014583/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-34899743243/10000000000) (-12103691993/5000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-39658857/2000000000) (-46146663/10000000000) hM hi10 (by norm_num)
  have hYI := isub (-1742679829/500000000) (-24009089701/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-7/32) (-3/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-424025/1024) (-2053946533203/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1297/128) (1953/128) hT h2s (by norm_num)
  have g1 := imul_nx (490689750919/10000000000) (355183458827/5000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (187038197/500000000) (12102148067/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (494430514859/10000000000) (722469065721/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-26174807433/10000000000) (-12103691993/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-164222136897/5000000000) (-30330489691/2000000000) hw hi10 (by norm_num)
  have hZI := isub (62738820511/5000000000) (316340581801/10000000000) g3 g4 (by norm_num)
  have hPR2 : (34924159899/5000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (4470639057/250000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9037662131/2500000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (27856405043/2000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (34924159899/5000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9037662131/2500000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (3/4) (7/8) (651/32) (745865/4194304) (34924159899/5000000000) (9037662131/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (323/16) ≤ t) (h4 : t ≤ (651/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (323/16) ≤ t ∧ t ≤ (651/32) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp141 rp142 h1 h2
  have hx2r : (111943269660280761/8000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (225619407272551467/16000000000000000) := imul_nn (111943269660280761/8000000000000000) (225619407272551467/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (747683/524288) (804701/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (379/256) (28509/524288) (by norm_num) hx2
  have hc2r : (359165141/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1443597171/10000000000) := cos_encl2 _ (379/256) (isub (359165141/10000000000) (1443597171/10000000000) (imul_nn (450357179/5000000000) (451023977/5000000000) pt140.1 hd2.1 (by norm_num)) (imul_px (-541549217/10000000000) (541549217/10000000000) pt140.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (9895458267/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5004141339/5000000000) := sin_encl2 _ (379/256) (iadd (9895458267/10000000000) (5004141339/5000000000) (imul_nn (994450857/1000000000) (79673859/80000000) pt140.2 hd2.1 (by norm_num)) (imul_px (-49050303/10000000000) (49050303/10000000000) pt140.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (359165141/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1443597171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (9895458267/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5004141339/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (179582527/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (787127121/10000000000) := imul_nn (179582527/10000000000) (787127121/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4947727953/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1091411217/2000000000) := imul_nn (4947727953/10000000000) (1091411217/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (10179582527/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (10787127121/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4947727953/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1091411217/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp144 rp145 h1 h2
  have hx3r : (177425884619749247/8000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (715196599923518349/32000000000000000) := imul_nn (177425884619749247/8000000000000000) (715196599923518349/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (3490371/1048576) (3670461/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (6993/2048) (90045/1048576) (by norm_num) hx3
  have hc3r : (-616329729/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2340692781/2500000000) := cos_encl2 _ (6993/2048) (isub (-616329729/625000000) (-2340692781/2500000000) (imul_py (-1203722069/1250000000) (-2398567559/2500000000) pt143.1 hd3.1 (by norm_num)) (imul_nx (-28937389/1250000000) (28937389/1250000000) pt143.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1761377923/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1858928779/10000000000) := sin_encl2 _ (6993/2048) (iadd (-1761377923/5000000000) (-1858928779/10000000000) (imul_py (-2695812229/10000000000) (-671468099/2500000000) pt143.2 hd3.1 (by norm_num)) (imul_nx (-826943617/10000000000) (826943617/10000000000) pt143.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-616329729/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2340692781/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1761377923/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1858928779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-47137027/125000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-624184481/2000000000) := imul_px (-47137027/125000000) (-624184481/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (-336776383/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-619642667/10000000000) := imul_px (-336776383/2500000000) (-619642667/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (6408620367/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1916551179/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3600622421/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2418706709/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp147 rp148 h1 h2
  have hx4r : (223886539320711717/8000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (45123881454481389/1600000000000000) := imul_nn (223886539320711717/8000000000000000) (45123881454481389/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (186979/65536) (201181/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (6065/2048) (7101/65536) (by norm_num) hx4
  have hc4r : (-2006459847/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299569547/312500000) := cos_encl2 _ (6065/2048) (isub (-2006459847/2000000000) (-299569547/312500000) (imul_py (-9838138041/10000000000) (-4890193349/5000000000) pt146.1 hd4.1 (by norm_num)) (imul_px (-97080597/5000000000) (97080597/5000000000) pt146.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (178857523/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2857925911/10000000000) := sin_encl2 _ (6065/2048) (iadd (178857523/2500000000) (2857925911/10000000000) (imul_nn (178141853/1000000000) (1791937473/10000000000) pt146.2 hd4.1 (by norm_num)) (imul_nx (-532994219/5000000000) (532994219/5000000000) pt146.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2006459847/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-299569547/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (178857523/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2857925911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-2982622107/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-2396555233/10000000000) := imul_px (-2982622107/10000000000) (-2396555233/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (178857437/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (849666941/10000000000) := imul_nn (178857437/10000000000) (849666941/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (171299913/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5269649483/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1889739929/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5687080359/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp150 rp151 h1 h2
  have hx5r : (519848445715912941/16000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (104774408099517849/3200000000000000) := imul_nn (519848445715912941/16000000000000000) (104774408099517849/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1126493/1048576) (1390499/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1229/1024) (132003/1048576) (by norm_num) hx5
  have hc5r : (2419645491/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (59939629/125000000) := cos_encl2 _ (1229/1024) (isub (2419645491/10000000000) (59939629/125000000) (imul_nn (898264681/2500000000) (3621757087/10000000000) pt149.1 hd5.1 (by norm_num)) (imul_px (-1173413233/10000000000) (1173413233/10000000000) pt149.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (70330431/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9777033701/10000000000) := sin_encl2 _ (1229/1024) (iadd (70330431/80000000) (9777033701/10000000000) (imul_nn (2311809791/2500000000) (2330274603/2500000000) pt149.2 hd5.1 (by norm_num)) (imul_px (-455935289/10000000000) (455935289/10000000000) pt149.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (2419645491/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (59939629/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (70330431/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9777033701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (24196439/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1172750313/10000000000) := imul_nn (24196439/500000000) (1172750313/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (879129811/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2391159973/10000000000) := imul_nn (879129811/5000000000) (2391159973/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (6109261/15625000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1610599949/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (138443487/250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2019560083/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp153 rp154 h1 h2
  have hx6r : (578738308560360083/16000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (233287082893608639/6400000000000000) := imul_nn (578738308560360083/16000000000000000) (233287082893608639/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (155807/32768) (164993/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (10025/2048) (4593/32768) (by norm_num) hx6
  have hc6r : (419967373/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (63890633/200000000) := cos_encl2 _ (10025/2048) (isub (419967373/10000000000) (63890633/200000000) (imul_nn (449582251/2500000000) (1816170019/10000000000) pt152.1 hd6.1 (by norm_num)) (imul_nx (-1378361631/10000000000) (1378361631/10000000000) pt152.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-10088260963/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-379301013/400000000) := sin_encl2 _ (10025/2048) (iadd (-10088260963/10000000000) (-379301013/400000000) (imul_py (-983369343/1000000000) (-4868546429/5000000000) pt152.2 hd6.1 (by norm_num)) (imul_px (-254567533/10000000000) (254567533/10000000000) pt152.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (419967373/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (63890633/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-10088260963/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-379301013/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (13998899/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (666078027/10000000000) := imul_nn (13998899/2000000000) (666078027/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1051729907/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-79020969/500000000) := imul_px (-1051729907/5000000000) (-79020969/500000000) hp6 hs6 (by norm_num)
  have hS6 : (795984307/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7108477823/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1717139833/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (812227619/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3056747/16777216) := rpow_mid 7 (by norm_num) rp156 rp157 h1 h2
  have hx7r : (628528978144564417/16000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (316696876758897201/8000000000000000) := imul_nn (628528978144564417/16000000000000000) (316696876758897201/8000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (830301/524288) (989859/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3555/2048) (79779/524288) (by norm_num) hx7
  have hc7r : (-3143938661/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-30736379/2500000000) := cos_encl2 _ (3555/2048) (isub (-3143938661/10000000000) (-30736379/2500000000) (imul_py (-205369071/1250000000) (-1623931609/10000000000) pt155.1 hd7.1 (by norm_num)) (imul_px (-1500986093/10000000000) (1500986093/10000000000) pt155.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9499910143/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1011411419/1000000000) := sin_encl2 _ (3555/2048) (iadd (9499910143/10000000000) (1011411419/1000000000) (imul_nn (4874956133/5000000000) (9864112067/10000000000) pt155.2 hd7.1 (by norm_num)) (imul_nx (-250002123/10000000000) (250002123/10000000000) pt155.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3143938661/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-30736379/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9499910143/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1011411419/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-143203513/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-17563629/10000000000) := imul_px (-143203513/2500000000) (-17563629/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1357128807/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1842754377/10000000000) := imul_nn (1357128807/10000000000) (1842754377/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3407107483/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3545457097/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4791408473/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (8340575329/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (339959/2097152) := rpow_mid 8 (by norm_num) rp159 rp160 h1 h2
  have hx8r : (671659617962285023/16000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1353716443634153277/32000000000000000) := imul_nn (671659617962285023/16000000000000000) (1353716443634153277/32000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (4487123/1048576) (4828205/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (9097/2048) (170541/1048576) (by norm_num) hx8
  have hc8r : (-4239347203/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1069470729/10000000000) := cos_encl2 _ (9097/2048) (isub (-4239347203/10000000000) (-1069470729/10000000000) (imul_py (-1336039699/5000000000) (-1318369267/5000000000) pt158.1 hd8.1 (by norm_num)) (imul_nx (-313453561/2000000000) (313453561/2000000000) pt158.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-629436091/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9074349747/10000000000) := sin_encl2 _ (9097/2048) (iadd (-629436091/625000000) (-9074349747/10000000000) (imul_py (-1927277787/2000000000) (-2377234567/2500000000) pt158.2 hd8.1 (by norm_num)) (imul_nx (-434588521/10000000000) (434588521/10000000000) pt158.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4239347203/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1069470729/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-629436091/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9074349747/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-687219733/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-133683713/10000000000) := imul_px (-687219733/10000000000) (-133683713/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-816278321/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-283573159/2500000000) := imul_px (-816278321/5000000000) (-283573159/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (10879551/40000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6957230481/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3158851831/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7206282693/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-869653811/10000000000) (0) hM hS8 (by norm_num)
  have e2 := imul_nn (31884660669/5000000000) (4581337923/312500000) hT hI8 (by norm_num)
  have e3 := icmul (-687219733/1250000000) (-133683713/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (57401909663/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (18191667979/1250000000) := iadd (57401909663/10000000000) (18191667979/1250000000) (iadd (62899667527/10000000000) (4581337923/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (54907733953/10000000000) (70768078799/5000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-900785337/10000000000) (0) hM hI8 (by norm_num)
  have f3 := icmul (-816278321/625000000) (-283573159/312500000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (63982075041/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (155497396071/10000000000) := isub (63982075041/10000000000) (155497396071/10000000000) (isub (54907733953/10000000000) (28487388587/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (85902467/10000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-16606162093/5000000000) (-22898532589/10000000000) hT hi8 (by norm_num)
  have hY := iadd (-16606162093/5000000000) (-11406315061/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3495156611/2500000000) (-674684989/2500000000) hT hr8 (by norm_num)
  have v2 := imul_nx (0) (204069581/10000000000) hM hi8 (by norm_num)
  have hYI := isub (-567387841/400000000) (-674684989/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-423929/1024) (-104329/256) hm hsq (by norm_num)
  have hwi := imul_nn (969/64) (651/32) hT h2s (by norm_num)
  have g1 := imul_nx (10896162573/2000000000) (284504271671/10000000000) hw hr8 (by norm_num)
  have g2 := imul_px (-16606162093/5000000000) (-17173899441/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (21268488679/10000000000) (26733037223/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3495156611/2500000000) (-2024054967/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (92452825329/2000000000) (675867289733/10000000000) hw hi8 (by norm_num)
  have hZI := isub (-689847916177/10000000000) (-116072045403/2500000000) g3 g4 (by norm_num)
  have hPR2 : (69029771481/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (164924197303/10000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2325821169/400000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (157753408859/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (69029771481/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2325821169/400000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (7/8) (1) (651/32) (339959/2097152) (69029771481/10000000000) (2325821169/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (651/32) ≤ t) (h4 : t ≤ (1307/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (651/32) ≤ t ∧ t ≤ (1307/64) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp107 rp108 h1 h2
  have hx2r : (225619407271959057/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (452971682496505019/32000000000000000) := imul_nn (225619407271959057/16000000000000000) (452971682496505019/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (1609397/1048576) (1666379/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3199/2048) (28491/1048576) (by norm_num) hx2
  have hc2r : (-183888343/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (359545817/10000000000) := cos_encl2 _ (3199/2048) (isub (-183888343/10000000000) (359545817/10000000000) (imul_nn (87812523/10000000000) (87844951/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-135850433/5000000000) (135850433/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (312298003/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500500251/2500000000) := sin_encl2 _ (3199/2048) (iadd (312298003/312500000) (2500500251/2500000000) (imul_nn (19523287/19531250) (2499903539/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-74589/312500000) (74589/312500000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-183888343/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (359545817/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (312298003/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2500500251/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-109340693/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2672341/125000000) := imul_px (-109340693/10000000000) (2672341/125000000) hp2 hc2 (by norm_num)
  have hi2 : (5449012473/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2973613489/5000000000) := imul_nn (5449012473/10000000000) (2973613489/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (9890659307/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (127672341/125000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5449012473/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2973613489/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp110 rp111 h1 h2
  have hx3r : (357598299961166439/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1435886261290381693/64000000000000000) := imul_nn (357598299961166439/16000000000000000) (1435886261290381693/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (114699/32768) (117525/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (7257/2048) (1413/32768) (by norm_num) hx3
  have hc3r : (-4685998149/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180522291/200000000) := cos_encl2 _ (7257/2048) (isub (-4685998149/5000000000) (-180522291/200000000) (imul_py (-9203333709/10000000000) (-9194777139/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-168662589/10000000000) (168662589/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1077052191/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1755426079/5000000000) := sin_encl2 _ (7257/2048) (iadd (-1077052191/2500000000) (-1755426079/5000000000) (imul_py (-3911348701/10000000000) (-3907712221/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-396860063/10000000000) (396860063/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4685998149/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-180522291/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1077052191/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1755426079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-822283017/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3451592983/10000000000) := imul_px (-822283017/2000000000) (-3451592983/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-236246819/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-671276251/5000000000) := imul_px (-236246819/1250000000) (-671276251/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2889622111/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6762194297/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3559037921/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1151168619/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp113 rp114 h1 h2
  have hx4r : (451238814544220829/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (90594336499242973/3200000000000000) := imul_nn (451238814544220829/16000000000000000) (90594336499242973/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (1609397/524288) (1666379/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (3199/1024) (28491/524288) (by norm_num) hx4
  have hc4r : (-10008003673/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9974146499/10000000000) := cos_encl2 _ (3199/1024) (isub (-10008003673/10000000000) (-9974146499/10000000000) (imul_py (-9998456653/10000000000) (-9983693519/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-477351/500000000) (477351/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-45989389/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (719021953/10000000000) := sin_encl2 _ (3199/1024) (iadd (-45989389/1250000000) (719021953/10000000000) (imul_nn (87711859/5000000000) (175683123/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-54333883/1000000000) (54333883/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-10008003673/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9974146499/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-45989389/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (719021953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-3538365063/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-2965330211/10000000000) := imul_px (-3538365063/10000000000) (-2965330211/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-16259711/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (254212753/10000000000) := imul_px (-16259711/1250000000) (254212753/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2240879159/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1898432043/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3428960233/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4858887229/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp116 rp117 h1 h2
  have hx5r : (1047744080993991717/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (210353535155253193/6400000000000000) := imul_nn (1047744080993991717/32000000000000000) (210353535155253193/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (1390487/1048576) (1522793/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2845/2048) (66153/1048576) (by norm_num) hx5
  have hc5r : (591145029/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2426896473/10000000000) := cos_encl2 _ (2845/2048) (isub (591145029/5000000000) (2426896473/10000000000) (imul_nn (1802795839/10000000000) (451597673/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-620505781/10000000000) (620505781/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9701958837/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4974728431/5000000000) := sin_encl2 _ (2845/2048) (iadd (9701958837/10000000000) (4974728431/5000000000) (imul_nn (9815921167/10000000000) (2458873633/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-11396233/1000000000) (11396233/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (591145029/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2426896473/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9701958837/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4974728431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (289151219/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (725811641/10000000000) := imul_nn (289151219/10000000000) (725811641/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (593199023/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (595116577/2000000000) := imul_nn (593199023/2500000000) (595116577/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (1265015189/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4522675727/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (232070253/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3917235057/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp119 rp120 h1 h2
  have hx6r : (1166435414466855771/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (468365925256446223/12800000000000000) := imul_nn (1166435414466855771/32000000000000000) (468365925256446223/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (5279363/1048576) (5426557/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (10455/2048) (73597/1048576) (by norm_num) hx6
  have hc6r : (1583969591/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2237158873/5000000000) := cos_encl2 _ (10455/2048) (isub (1583969591/5000000000) (2237158873/5000000000) (imul_nn (3816416659/10000000000) (3825840269/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-648477477/10000000000) (648477477/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9507733441/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8947923057/10000000000) := sin_encl2 _ (10455/2048) (iadd (-9507733441/10000000000) (-8947923057/10000000000) (imul_py (-4619603507/5000000000) (-2304112371/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-268526427/10000000000) (268526427/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1583969591/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2237158873/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9507733441/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8947923057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (660532401/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (233422981/2000000000) := imul_nn (660532401/10000000000) (233422981/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2480069151/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-373138041/2000000000) := imul_px (-2480069151/10000000000) (-373138041/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (3190562779/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (711223829/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1660843587/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5968779909/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp122 rp123 h1 h2
  have hx7r : (1266787507034400729/32000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (635826141204114657/16000000000000000) := imul_nn (1266787507034400729/32000000000000000) (635826141204114657/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (1979401/1048576) (2139127/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2011/1024) (79863/1048576) (by norm_num) hx7
  have hc7r : (-4533817507/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-311561079/1000000000) := cos_encl2 _ (2011/1024) (isub (-4533817507/10000000000) (-311561079/1000000000) (imul_py (-76605377/200000000) (-3819159447/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-703548657/10000000000) (703548657/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8918853773/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1905819567/2000000000) := sin_encl2 _ (2011/1024) (iadd (8918853773/10000000000) (1905819567/2000000000) (imul_nn (4605289829/5000000000) (184747439/200000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-58345177/2000000000) (58345177/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4533817507/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-311561079/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8918853773/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1905819567/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1053515153/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-567651889/10000000000) := imul_px (-1053515153/10000000000) (-567651889/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (162497967/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1107129803/5000000000) := imul_nn (162497967/1000000000) (1107129803/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1068523813/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5122138743/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1236666711/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1636607903/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp125 rp126 h1 h2
  have hx8r : (1353716443632964551/32000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2717830094976710189/64000000000000000) := imul_nn (1353716443632964551/32000000000000000) (2717830094976710189/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 6 (4827751/1048576) (4998553/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2399/512) (85401/1048576) (by norm_num) hx8
  have hc8r : (-27063571/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (27332767/500000000) := cos_encl2 _ (2399/512) (isub (-27063571/250000000) (27332767/500000000) (imul_py (-268388823/10000000000) (-267498677/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-814154017/10000000000) (814154017/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5009128291/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9941384583/10000000000) := sin_encl2 _ (2399/512) (iadd (-5009128291/5000000000) (-9941384583/10000000000) (imul_py (-2499099431/2500000000) (-9963243441/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-10929429/5000000000) (10929429/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-27063571/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (27332767/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5009128291/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9941384583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-11378839/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (114920221/10000000000) := imul_px (-11378839/500000000) (114920221/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-421216137/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-805773007/5000000000) := imul_px (-421216137/2000000000) (-805773007/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (954735423/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1309264741/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2840586159/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6571493501/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp135 rp136 h1 h2
  have hx9r : (357598299961317471/8000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2871772522579604077/64000000000000000) := imul_nn (357598299961317471/8000000000000000) (2871772522579604077/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (376065/524288) (466175/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1645/2048) (45055/524288) (by norm_num) hx9
  have hc9r : (6299882421/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1512460701/2000000000) := cos_encl2 _ (1645/2048) (isub (6299882421/10000000000) (1512460701/2000000000) (imul_nn (6918272891/10000000000) (1388782607/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-61839047/1000000000) (61839047/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (6572675923/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948176341/2500000000) := sin_encl2 _ (1645/2048) (iadd (6572675923/10000000000) (1948176341/2500000000) (imul_nn (1433881041/2000000000) (3597988041/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-298364641/5000000000) (298364641/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6299882421/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1512460701/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (6572675923/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1948176341/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (230308393/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (727683507/5000000000) := imul_nn (230308393/2500000000) (727683507/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (961124243/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2929117/19531250) := imul_nn (961124243/10000000000) (2929117/19531250) hp9 hs9 (by norm_num)
  have hS9 : (1415352209/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3346212989/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1900855201/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1614240281/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2237275/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (745865/4194304) := rpow_mid 10 (by norm_num) rp138 rp139 h1 h2
  have hx10r : (149898289553851461/3200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1504739358272191983/32000000000000000) := imul_nn (149898289553851461/3200000000000000) (1504739358272191983/32000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (187469/65536) (199283/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (6043/2048) (5907/65536) (by norm_num) hx10
  have hc10r : (-1997870291/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9607409047/10000000000) := cos_encl2 _ (6043/2048) (isub (-1997870291/2000000000) (-9607409047/10000000000) (imul_py (-4909160727/5000000000) (-1222304881/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-171030001/10000000000) (171030001/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (251211519/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (695619123/2500000000) := sin_encl2 _ (6043/2048) (iadd (251211519/2500000000) (695619123/2500000000) (imul_nn (1889807393/10000000000) (75900607/400000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-884961317/10000000000) (884961317/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-1997870291/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9607409047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (251211519/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (695619123/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-14211097/80000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-640583517/5000000000) := imul_px (-14211097/80000000) (-640583517/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (26799643/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (98960487/2000000000) := imul_nn (26799643/2000000000) (98960487/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1054317293/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (84550921/156250000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3935708617/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (13384381/15625000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2058263/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2777639/16777216) := rpow_mid 11 (by norm_num) rp161 rp162 h1 h2
  have hx11r : (780514911295564767/16000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (3134049121548636741/64000000000000000) := imul_nn (780514911295564767/16000000000000000) (3134049121548636741/64000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 7 (2516519/524288) (2614745/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (5011/1024) (49113/524288) (by norm_num) hx11
  have hc11r : (174486483/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2723188743/10000000000) := cos_encl2 _ (5011/1024) (isub (174486483/2000000000) (2723188743/10000000000) (imul_nn (896928953/5000000000) (450440813/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_nx (-921425491/10000000000) (921425491/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-5002562281/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1924880891/2000000000) := sin_encl2 _ (5011/1024) (iadd (-5002562281/5000000000) (-1924880891/2000000000) (imul_py (-2459085821/2500000000) (-9793185733/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-84390639/5000000000) (84390639/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (174486483/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2723188743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-5002562281/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1924880891/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (13378973/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (90170327/2000000000) := imul_nn (13378973/1250000000) (90170327/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (-1656450283/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-1180741523/10000000000) := imul_px (-1656450283/10000000000) (-1180741523/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1161349077/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5862110579/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1139629167/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7385262317/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-293105529/2000000000) (-72584317/5000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (11592165433/2500000000) (3770522597/250000000) hT hI11 (by norm_num)
  have e3 := icmul (147168703/1250000000) (991873597/2000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (46080483711/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (155635103231/10000000000) := iadd (46080483711/10000000000) (155635103231/10000000000) (iadd (44903134087/10000000000) (75337867623/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4725239057/2000000000) (119715289481/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-92315779/500000000) (-284907291/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (-18220953113/10000000000) (-12988156753/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (36899259329/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (69891279087/5000000000) := isub (36899259329/10000000000) (69891279087/5000000000) (isub (1494443911/625000000) (121561605061/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-112712909/10000000000) (-13378973/10000000000) hM hr11 (by norm_num)
  have u2 := imul_px (-2114238789/625000000) (-12010355179/5000000000) hT hi11 (by norm_num)
  have hY := iadd (-33940533533/10000000000) (-24034089331/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (435485571/2000000000) (4603617867/5000000000) hT hr11 (by norm_num)
  have v2 := imul_nx (14759269/1000000000) (414112571/10000000000) hM hi11 (by norm_num)
  have hYI := isub (440828821/2500000000) (2264910761/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-7/32) (-3/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4172717285157/10000000000) (-423897/1024) hm hsq (by norm_num)
  have hwi := imul_nn (651/64) (3921/256) hT h2s (by norm_num)
  have g1 := imul_py (-188127641041/10000000000) (-4430708217/1000000000) hw hr11 (by norm_num)
  have g2 := imul_px (-6342716367/2500000000) (-12010355179/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-213498506509/10000000000) (-56317437349/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1088713927/10000000000) (6905426801/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_nx (244391010437/5000000000) (172797468197/2500000000) hw hi11 (by norm_num)
  have hZI := isub (-690101158861/10000000000) (-481876594073/10000000000) g3 g4 (by norm_num)
  have hPR2 : (56480115447/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (86089361373/5000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6785349681/2500000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (67625160137/5000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (56480115447/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6785349681/2500000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (3/4) (7/8) (1307/64) (2777639/16777216) (56480115447/10000000000) (6785349681/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

end RB2_GX_c7
end EM

#print axioms EM.RB2_GX_c7.tile0
#print axioms EM.RB2_GX_c7.tile1
#print axioms EM.RB2_GX_c7.tile2
#print axioms EM.RB2_GX_c7.tile3
#print axioms EM.RB2_GX_c7.tile4
#print axioms EM.RB2_GX_c7.tile5
#print axioms EM.RB2_GX_c7.tile6
#print axioms EM.RB2_GX_c7.tile7
