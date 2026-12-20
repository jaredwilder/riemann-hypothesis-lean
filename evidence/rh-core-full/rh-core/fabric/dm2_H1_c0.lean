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
namespace RB2_H1_c0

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

theorem pt0 : ((-1783643703/2500000000) ≤ Real.cos (1003/256) ∧ Real.cos (1003/256) ≤ (-7134574811/10000000000)) ∧ ((-218968289/312500000) ≤ Real.sin (1003/256) ∧ Real.sin (1003/256) ≤ (-7006985247/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4480329419/5000000000) ≤ Real.cos (461/128) ∧ Real.cos (461/128) ≤ (-8960658837/10000000000)) ∧ ((-1109802719/2500000000) ≤ Real.sin (461/128) ∧ Real.sin (461/128) ≤ (-35513687/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((185491691/10000000000) ≤ Real.cos (3179/2048) ∧ Real.cos (3179/2048) ≤ (46372923/2500000000)) ∧ ((9998279493/10000000000) ≤ Real.sin (3179/2048) ∧ Real.sin (3179/2048) ≤ (4999139747/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((1237189917/10000000000) ≤ Real.cos (9905/2048) ∧ Real.cos (9905/2048) ≤ (618594959/5000000000)) ∧ ((-1240396617/1250000000) ≤ Real.sin (9905/2048) ∧ Real.sin (9905/2048) ≤ (-1984634587/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((3282668877/10000000000) ≤ Real.cos (633/512) ∧ Real.cos (633/512) ≤ (1641334439/5000000000)) ∧ ((9445850149/10000000000) ≤ Real.sin (633/512) ∧ Real.sin (633/512) ≤ (188917003/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-467366361/500000000) ≤ Real.cos (3589/1024) ∧ Real.cos (3589/1024) ≤ (-9347327219/10000000000)) ∧ ((-3553515703/10000000000) ≤ Real.sin (3589/1024) ∧ Real.sin (3589/1024) ≤ (-1776757851/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((859179907/1250000000) ≤ Real.cos (11203/2048) ∧ Real.cos (11203/2048) ≤ (6873439257/10000000000)) ∧ ((-7263321059/10000000000) ≤ Real.sin (11203/2048) ∧ Real.sin (11203/2048) ≤ (-3631660529/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 17 32 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 16 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((6054937847/10000000000) ≤ Real.cos (1885/2048) ∧ Real.cos (1885/2048) ≤ (756867231/1250000000)) ∧ ((397925017/500000000) ≤ Real.sin (1885/2048) ∧ Real.sin (1885/2048) ≤ (7958500341/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 17 32 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 16 32 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-7835724339/10000000000) ≤ Real.cos (5061/2048) ∧ Real.cos (5061/2048) ≤ (-3917862169/5000000000)) ∧ ((6213004433/10000000000) ≤ Real.sin (5061/2048) ∧ Real.sin (5061/2048) ≤ (3106502217/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 17 32 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 16 32 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-7438776013/10000000000) ≤ Real.cos (7933/2048) ∧ Real.cos (7933/2048) ≤ (-1859694003/2500000000)) ∧ ((-835394849/1250000000) ≤ Real.sin (7933/2048) ∧ Real.sin (7933/2048) ≤ (-6683158791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 17 32 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 16 32 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((1069162149/2500000000) ≤ Real.cos (2639/512) ∧ Real.cos (2639/512) ≤ (4276648597/10000000000)) ∧ ((-1807874739/2000000000) ≤ Real.sin (2639/512) ∧ Real.sin (2639/512) ≤ (-4519686847/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 17 32 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 16 32 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((9988081439/10000000000) ≤ Real.cos (25/512) ∧ Real.cos (25/512) ≤ (62425509/62500000)) ∧ ((488087247/10000000000) ≤ Real.sin (25/512) ∧ Real.sin (25/512) ≤ (30505453/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 17 32 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 16 32 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 18 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 17 32 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 18 32 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 17 32 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 18 32 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 17 32 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 18 32 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 17 32 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt56 : ((-139368083/200000000) ≤ Real.cos (1009/256) ∧ Real.cos (1009/256) ≤ (-6968404149/10000000000)) ∧ ((-7172262099/10000000000) ≤ Real.sin (1009/256) ∧ Real.sin (1009/256) ≤ (-3586131049/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-70318329/80000000) ≤ Real.cos (1863/512) ∧ Real.cos (1863/512) ≤ (-2197447781/2500000000)) ∧ ((-476860273/1000000000) ≤ Real.sin (1863/512) ∧ Real.sin (1863/512) ≤ (-4768602729/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-283209797/10000000000) ≤ Real.cos (3275/2048) ∧ Real.cos (3275/2048) ≤ (-70802449/2500000000)) ∧ ((4997994403/5000000000) ≤ Real.sin (3275/2048) ∧ Real.sin (3275/2048) ≤ (9995988807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((443234537/2500000000) ≤ Real.cos (313/64) ∧ Real.cos (313/64) ≤ (1772938149/10000000000)) ∧ ((-9841579667/10000000000) ≤ Real.sin (313/64) ∧ Real.sin (313/64) ≤ (-4920789833/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((2705086369/10000000000) ≤ Real.cos (83/64) ∧ Real.cos (83/64) ≤ (270508637/1000000000)) ∧ ((240679387/250000000) ≤ Real.sin (83/64) ∧ Real.sin (83/64) ≤ (9627175481/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((-2273238933/2500000000) ≤ Real.cos (7313/2048) ∧ Real.cos (7313/2048) ≤ (-9092955731/10000000000)) ∧ ((-416150887/1000000000) ≤ Real.sin (7313/2048) ∧ Real.sin (7313/2048) ≤ (-4161508869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((1841684299/2500000000) ≤ Real.cos (11347/2048) ∧ Real.cos (11347/2048) ≤ (7366737197/10000000000)) ∧ ((-6762483499/10000000000) ≤ Real.sin (11347/2048) ∧ Real.sin (11347/2048) ≤ (-3381241749/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((2724070551/5000000000) ≤ Real.cos (2037/2048) ∧ Real.cos (2037/2048) ≤ (5448141103/10000000000)) ∧ ((2096392117/2500000000) ≤ Real.sin (2037/2048) ∧ Real.sin (2037/2048) ≤ (8385568469/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((-8293994299/10000000000) ≤ Real.cos (1305/512) ∧ Real.cos (1305/512) ≤ (-4146997149/5000000000)) ∧ ((1396640133/2500000000) ≤ Real.sin (1305/512) ∧ Real.sin (1305/512) ≤ (5586560533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((-6873245129/10000000000) ≤ Real.cos (8099/2048) ∧ Real.cos (8099/2048) ≤ (-859155641/1250000000)) ∧ ((-7263504761/10000000000) ≤ Real.sin (8099/2048) ∧ Real.sin (8099/2048) ≤ (-181587619/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((5019849073/10000000000) ≤ Real.cos (1341/256) ∧ Real.cos (1341/256) ≤ (2509924537/5000000000)) ∧ ((-8648763801/10000000000) ≤ Real.sin (1341/256) ∧ Real.sin (1341/256) ≤ (-43243819/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 19 32 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 18 32 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 19 32 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 18 32 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 19 32 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 18 32 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 19 32 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 18 32 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 19 32 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 18 32 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 19 32 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 18 32 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 19 32 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 18 32 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 20 32 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 19 32 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 20 32 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 19 32 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 20 32 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 19 32 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 20 32 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 19 32 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 20 32 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 19 32 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 20 32 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 19 32 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 20 32 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 19 32 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 10 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 9 16 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 10 16 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 9 16 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 10 16 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 9 16 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 10 16 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 9 16 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 10 16 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 9 16 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt125 : ((990801167/1000000000) ≤ Real.cos (139/1024) ∧ Real.cos (139/1024) ≤ (9908011671/10000000000)) ∧ ((338314271/2500000000) ≤ Real.sin (139/1024) ∧ Real.sin (139/1024) ≤ (270651417/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp126 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 10 16 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 9 16 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt128 : ((-3400992927/5000000000) ≤ Real.cos (8119/2048) ∧ Real.cos (8119/2048) ≤ (-6801985853/10000000000)) ∧ ((-45814243/62500000) ≤ Real.sin (8119/2048) ∧ Real.sin (8119/2048) ≤ (-7330278879/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((-8606820329/10000000000) ≤ Real.cos (941/256) ∧ Real.cos (941/256) ≤ (-1075852541/1250000000)) ∧ ((-5091428467/10000000000) ≤ Real.sin (941/256) ∧ Real.sin (941/256) ≤ (-2545714233/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-93911139/1250000000) ≤ Real.cos (3371/2048) ∧ Real.cos (3371/2048) ≤ (-751289111/10000000000)) ∧ ((9971738297/10000000000) ≤ Real.sin (3371/2048) ∧ Real.sin (3371/2048) ≤ (4985869149/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((2303479549/10000000000) ≤ Real.cos (10127/2048) ∧ Real.cos (10127/2048) ≤ (46069591/200000000)) ∧ ((-9731083289/10000000000) ≤ Real.sin (10127/2048) ∧ Real.sin (10127/2048) ≤ (-1216385411/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((2117590249/10000000000) ≤ Real.cos (695/512) ∧ Real.cos (695/512) ≤ (8470361/40000000)) ∧ ((9773219097/10000000000) ≤ Real.sin (695/512) ∧ Real.sin (695/512) ≤ (4886609549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((-4400703507/5000000000) ≤ Real.cos (7447/2048) ∧ Real.cos (7447/2048) ≤ (-8801407013/10000000000)) ∧ ((-18543473/39062500) ≤ Real.sin (7447/2048) ∧ Real.sin (7447/2048) ≤ (-4747129087/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((3910294027/5000000000) ≤ Real.cos (5745/1024) ∧ Real.cos (5745/1024) ≤ (1564117611/2000000000)) ∧ ((-6232046413/10000000000) ≤ Real.sin (5745/1024) ∧ Real.sin (5745/1024) ≤ (-1558011603/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((962269493/2000000000) ≤ Real.cos (2189/2048) ∧ Real.cos (2189/2048) ≤ (2405673733/5000000000)) ∧ ((4383233269/5000000000) ≤ Real.sin (2189/2048) ∧ Real.sin (2189/2048) ≤ (8766466539/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-2175574411/2500000000) ≤ Real.cos (5379/2048) ∧ Real.cos (5379/2048) ≤ (-8702297643/10000000000)) ∧ ((4926460769/10000000000) ≤ Real.sin (5379/2048) ∧ Real.sin (5379/2048) ≤ (492646077/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((-195705709/312500000) ≤ Real.cos (8265/2048) ∧ Real.cos (8265/2048) ≤ (-6262582687/10000000000)) ∧ ((-7796156623/10000000000) ≤ Real.sin (8265/2048) ∧ Real.sin (8265/2048) ≤ (-3898078311/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (147/10) ≤ t) (h4 : t ≤ (169733/11520)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/10) ≤ t ∧ t ≤ (169733/11520) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (50946317771087529/5000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (58824975199066018661/5760000000000000000) := imul_nn (50946317771087529/5000000000000000) (58824975199066018661/5760000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4095819/1048576) (4120757/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1003/256) (12469/1048576) (by norm_num) hx2
  have hc2r : (-902237179/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-88134347/125000000) := cos_encl2 _ (1003/256) (isub (-902237179/1250000000) (-88134347/125000000) (imul_py (-1783643703/2500000000) (-356703519/500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4166131/500000000) (4166131/500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-3545912541/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6921650003/10000000000) := sin_encl2 _ (1003/256) (iadd (-3545912541/5000000000) (-6921650003/10000000000) (imul_py (-218968289/312500000) (-7006489837/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-42419917/5000000000) (42419917/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-902237179/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-88134347/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-3545912541/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6921650003/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-318989089/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-609849837/1250000000) := imul_px (-318989089/625000000) (-609849837/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-5014678789/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1197367221/2500000000) := imul_px (-5014678789/10000000000) (-1197367221/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (306010911/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (640150163/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5014678789/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1197367221/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (80748003217037583/5000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (186470759592655207267/11520000000000000000) := imul_nn (80748003217037583/5000000000000000) (186470759592655207267/11520000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (117401/32768) (118631/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (461/128) (615/32768) (by norm_num) hx3
  have hc3r : (-9043975327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4437882077/5000000000) := cos_encl2 _ (461/128) (isub (-9043975327/10000000000) (-4437882077/5000000000) (imul_py (-4480329419/5000000000) (-8959080643/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-83316489/10000000000) (83316489/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-575923413/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-266890787/625000000) := sin_encl2 _ (461/128) (iadd (-575923413/1250000000) (-266890787/625000000) (imul_py (-1109802719/2500000000) (-221921451/500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-42044107/2500000000) (42044107/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9043975327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4437882077/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-575923413/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-266890787/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2610771557/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4951479437/10000000000) := imul_px (-2610771557/5000000000) (-4951479437/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2660077077/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-148889067/625000000) := imul_px (-2660077077/10000000000) (-148889067/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-162684269/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (169721867/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-3837377933/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-1792923489/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (101892635542243413/5000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (11764995039805667587/576000000000000000) := imul_nn (101892635542243413/5000000000000000) (11764995039805667587/576000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1602963/1048576) (1652333/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3179/2048) (24685/1048576) (by norm_num) hx4
  have hc4r : (-49933711/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (210432847/5000000000) := cos_encl2 _ (3179/2048) (isub (-49933711/10000000000) (210432847/5000000000) (imul_nn (185440291/10000000000) (46372923/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-117687001/5000000000) (117687001/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4995571113/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5001323119/5000000000) := sin_encl2 _ (3179/2048) (iadd (4995571113/5000000000) (5001323119/5000000000) (imul_nn (999550897/1000000000) (4999139747/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-545843/1250000000) (545843/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-49933711/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (210432847/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4995571113/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5001323119/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-12483431/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (105216449/5000000000) := imul_px (-12483431/5000000000) (105216449/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4783773773/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (625165539/1250000000) := imul_nn (4783773773/10000000000) (625165539/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (-1751677/50000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (76030953/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2890982093/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-542592411/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (236587373127675549/10000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (27317472519132815767/1152000000000000000) := imul_nn (236587373127675549/10000000000000000) (27317472519132815767/1152000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2521395/524288) (2549965/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (9905/2048) (14285/524288) (by norm_num) hx5
  have hc5r : (241589801/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (376890351/2500000000) := cos_encl2 _ (9905/2048) (isub (241589801/2500000000) (376890351/2500000000) (imul_nn (123673069/1000000000) (618594959/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-135185743/5000000000) (135185743/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9956882001/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977156107/2000000000) := sin_encl2 _ (9905/2048) (iadd (-9956882001/10000000000) (-1977156107/2000000000) (imul_py (-1240396617/1250000000) (-6199681/6250000) pt9.2 hd5.1 (by norm_num)) (imul_px (-6741813/2000000000) (6741813/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (241589801/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (376890351/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9956882001/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1977156107/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (410970453/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (337101109/5000000000) := imul_nn (410970453/10000000000) (337101109/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-4452854727/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2102098107/5000000000) := imul_px (-4452854727/10000000000) (-2102098107/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (60635053/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1054356983/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-367191841/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3187282929/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (263388641976386787/10000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (60824141998127304337/2304000000000000000) := imul_nn (263388641976386787/10000000000000000) (60824141998127304337/2304000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (39519/32768) (41505/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (633/512) (993/32768) (by norm_num) hx6
  have hc6r : (2994914971/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3568915497/10000000000) := cos_encl2 _ (633/512) (isub (2994914971/10000000000) (3568915497/10000000000) (imul_nn (328116159/1000000000) (1641334439/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-286246619/10000000000) (286246619/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1868407019/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9545328001/10000000000) := sin_encl2 _ (633/512) (iadd (1868407019/2000000000) (9545328001/10000000000) (imul_nn (4720756473/5000000000) (188917003/200000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-99477851/10000000000) (99477851/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2994914971/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3568915497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1868407019/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9545328001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1156089593/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1457004129/10000000000) := imul_nn (1156089593/10000000000) (1457004129/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (901547261/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3896865119/10000000000) := imul_nn (901547261/2500000000) (3896865119/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (608362323/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (313920139/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-116801493/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2477700739/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (286048791910993713/10000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27523763944146389461/960000000000000000) := imul_nn (286048791910993713/10000000000000000) (27523763944146389461/960000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3640565/1048576) (3709707/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3589/1024) (34571/1048576) (by norm_num) hx7
  have hc7r : (-9464484767/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9225089463/10000000000) := cos_encl2 _ (3589/1024) (isub (-9464484767/10000000000) (-9225089463/10000000000) (imul_py (-467366361/500000000) (-934224701/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-117157547/10000000000) (117157547/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-3861692173/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-40542599/125000000) := sin_encl2 _ (3589/1024) (iadd (-3861692173/10000000000) (-40542599/125000000) (imul_py (-3553515703/10000000000) (-355158439/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-30817647/1000000000) (30817647/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-9464484767/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9225089463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-3861692173/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-40542599/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-3577240349/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1640521951/5000000000) := imul_px (-3577240349/10000000000) (-1640521951/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1459582999/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-576783771/5000000000) := imul_px (-1459582999/10000000000) (-576783771/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (-2360515703/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (-76968279/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-207889231/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-3631268281/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (305677906626798447/10000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (352949851194094835891/11520000000000000000) := imul_nn (305677906626798447/10000000000000000) (352949851194094835891/11520000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5699059/1048576) (5772813/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (11203/2048) (36877/1048576) (by norm_num) hx8
  have hc8r : (264549897/400000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7128880437/10000000000) := cos_encl2 _ (11203/2048) (isub (264549897/400000000) (7128880437/10000000000) (imul_nn (1373837721/2000000000) (6873439257/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-12772059/500000000) (12772059/500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7329151/9765625) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1754274933/2500000000) := sin_encl2 _ (11203/2048) (iadd (-7329151/9765625) (-1754274933/2500000000) (imul_py (-7263321059/10000000000) (-7258829297/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-48345913/2000000000) (48345913/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (264549897/400000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7128880437/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7329151/9765625) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1754274933/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2191194181/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2520440869/10000000000) := imul_nn (2191194181/10000000000) (2520440869/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-165839823/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2324828439/10000000000) := imul_px (-165839823/625000000) (-2324828439/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-84660761/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1750758079/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-7850667943/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-74451209/125000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (80748003217071687/2500000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (372941519185159861363/11520000000000000000) := imul_nn (80748003217071687/2500000000000000) (372941519185159861363/11520000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (926177/1048576) (1004063/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1885/2048) (38943/1048576) (by norm_num) hx9
  have hc9r : (2877595899/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3175254053/5000000000) := cos_encl2 _ (1885/2048) (isub (2877595899/5000000000) (3175254053/5000000000) (imul_nn (756345257/1250000000) (756867231/1250000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-147785129/5000000000) (147785129/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (772813779/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2045843577/2500000000) := sin_encl2 _ (1885/2048) (iadd (772813779/1000000000) (2045843577/2500000000) (imul_nn (7953011757/10000000000) (7958500341/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-224873967/10000000000) (224873967/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2877595899/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3175254053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (772813779/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2045843577/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (55971667/312500000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (423367409/2000000000) := imul_nn (55971667/312500000) (423367409/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (1202550379/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2727792737/10000000000) := imul_nn (1202550379/5000000000) (2727792737/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (810885911/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (966898781/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1089113437/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3228303983/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (33848000866998717/1000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65137445931551635259/1920000000000000000) := imul_nn (33848000866998717/1000000000000000) (65137445931551635259/1920000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (2550211/1048576) (2632253/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (5061/2048) (41021/1048576) (by norm_num) hx10
  have hc10r : (-8078781261/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7586671413/10000000000) := cos_encl2 _ (5061/2048) (isub (-8078781261/10000000000) (-7586671413/10000000000) (imul_py (-7835724339/10000000000) (-1565945667/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-121528461/5000000000) (121528461/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2950855669/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6519543253/10000000000) := sin_encl2 _ (5061/2048) (iadd (2950855669/5000000000) (6519543253/10000000000) (imul_nn (6208250157/10000000000) (3106502217/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-306538819/10000000000) (306538819/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-8078781261/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7586671413/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2950855669/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6519543253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-2554736137/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1116274541/5000000000) := imul_px (-2554736137/10000000000) (-1116274541/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1736711597/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (515415389/2500000000) := imul_nn (1736711597/10000000000) (515415389/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (-186592863/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (817523021/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-927213897/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1166642427/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (176245302550611399/5000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (45222439815337478531/1280000000000000000) := imul_nn (176245302550611399/5000000000000000) (45222439815337478531/1280000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (4019149/1048576) (4104243/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (7933/2048) (42547/1048576) (by norm_num) hx11
  have hc11r : (-7709951739/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7161476647/10000000000) := cos_encl2 _ (7933/2048) (isub (-7709951739/10000000000) (-7161476647/10000000000) (imul_py (-7438776013/10000000000) (-7432652373/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_nx (-135587863/5000000000) (135587863/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-1746248607/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-796977693/1250000000) := sin_encl2 _ (7933/2048) (iadd (-1746248607/2500000000) (-796977693/1250000000) (imul_py (-835394849/1250000000) (-333882859/500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-75458909/2500000000) (75458909/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-7709951739/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-7161476647/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-1746248607/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-796977693/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-290579857/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1001688031/5000000000) := imul_px (-290579857/1250000000) (-1001688031/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (-1053027957/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-891797103/5000000000) := imul_px (-1053027957/5000000000) (-891797103/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-3257603171/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-18416501/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-2907455751/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2950236633/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (365281277518698261/10000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (421770660388618175569/11520000000000000000) := imul_nn (365281277518698261/10000000000000000) (421770660388618175569/11520000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (5360527/1048576) (5448817/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2639/512) (44145/1048576) (by norm_num) hx12
  have hc12r : (973075353/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2328602901/5000000000) := cos_encl2 _ (2639/512) (isub (973075353/2500000000) (2328602901/5000000000) (imul_nn (4272858617/10000000000) (4276648597/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-76111441/2000000000) (76111441/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9219420399/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8851316269/10000000000) := sin_encl2 _ (2639/512) (iadd (-9219420399/10000000000) (-8851316269/10000000000) (imul_py (-1807874739/2000000000) (-9031362973/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_px (-11252919/625000000) (11252919/625000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (973075353/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (2328602901/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9219420399/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8851316269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (1039659599/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (1344420321/10000000000) := imul_nn (1039659599/10000000000) (1344420321/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-1330709513/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-147765341/625000000) := imul_px (-1330709513/5000000000) (-147765341/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-554485893/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (976090301/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-264885329/312500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-5314482089/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (377047555546708053/10000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (43535654929017063119/1152000000000000000) := imul_nn (377047555546708053/10000000000000000) (43535654929017063119/1152000000000000000) hT hL13 (by norm_num)
  have hx13 := ared 6 (5655/1048576) (96745/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (25/512) (45545/1048576) (by norm_num) hx13
  have hc13r : (4978729763/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10009281557/10000000000) := cos_encl2 _ (25/512) (isub (4978729763/5000000000) (10009281557/10000000000) (imul_nn (9978659643/10000000000) (62425509/62500000) pt33.1 hd13.1 (by norm_num)) (imul_px (-21200117/10000000000) (21200117/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (13448387/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (230480133/2500000000) := sin_encl2 _ (25/512) (iadd (13448387/2500000000) (230480133/2500000000) (imul_nn (30476677/625000000) (30505453/625000000) pt33.2 hd13.1 (by norm_num)) (imul_px (-108458321/2500000000) (108458321/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (4978729763/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (10009281557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (13448387/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (230480133/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (254897711/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (347009589/1250000000) := imul_nn (254897711/1000000000) (347009589/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (215163/156250000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (31961861/1250000000) := imul_nn (215163/156250000) (31961861/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (165516769/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (3752167013/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-264455003/312500000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-5058787201/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-1876083507/10000000000) (-15517197/1000000000) hM hS13 (by norm_num)
  have e2 := imul_px (-62342695867/5000000000) (-37182085927/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (3313670243/1000000000) (4511124657/1250000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-93424772811/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (-4803793321/1250000000) := iadd (-93424772811/10000000000) (-4803793321/1250000000) (iadd (-126561475241/10000000000) (-4657458989/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (304137063/625000000) (5528355587/1000000000) hT hS13 (by norm_num)
  have f2 := imul_nx (4742613/20000000) (264455003/625000000) hM hI13 (by norm_num)
  have f3 := icmul (2797119/156250000) (415504193/1250000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-336140073/1250000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (26366616877/5000000000) := isub (-336140073/1250000000) (26366616877/5000000000) (isub (1984103/31250000) (5291224937/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-347009589/2500000000) (-59741651/500000000) hM hr13 (by norm_num)
  have u2 := imul_nn (4048507/200000000) (941837249/2500000000) hT hi13 (by norm_num)
  have hY := iadd (-592806503/5000000000) (321564497/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (37469963517/10000000000) (10225517113/2500000000) hT hr13 (by norm_num)
  have v2 := imul_py (-31961861/2500000000) (-645489/1000000000) hM hi13 (by norm_num)
  have hYI := isub (37476418407/10000000000) (5128739487/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1086747628257/5000000000) (-346119/1600) hm hsq (by norm_num)
  have hwi := imul_nn (0) (9208604601/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-301689478263/5000000000) (-55140588021/1000000000) hw hr13 (by norm_num)
  have g2 := imul_nn (0) (235459313/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (-301689478263/5000000000) (-551170420897/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (2556379279/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_py (-55575162619/10000000000) (-595776019/2000000000) hw hi13 (by norm_num)
  have hZI := isub (595776019/2000000000) (29065770949/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-98578844623/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (-10342670947/2500000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-23184983147/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (34367662641/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10342670947/2500000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_neg (d := (10342670947/2500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 13 σ t (1/2) (17/32) (169733/11520) (4653165/16777216) (10342670947/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (147/10) ≤ t) (h4 : t ≤ (169733/11520)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/10) ≤ t ∧ t ≤ (169733/11520) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp36 rp37 h1 h2
  have hx2r : (50946317771087529/5000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (58824975199066018661/5760000000000000000) := imul_nn (50946317771087529/5000000000000000) (58824975199066018661/5760000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4095819/1048576) (4120757/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1003/256) (12469/1048576) (by norm_num) hx2
  have hc2r : (-902237179/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-88134347/125000000) := cos_encl2 _ (1003/256) (isub (-902237179/1250000000) (-88134347/125000000) (imul_py (-1783643703/2500000000) (-356703519/500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4166131/500000000) (4166131/500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-3545912541/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6921650003/10000000000) := sin_encl2 _ (1003/256) (iadd (-3545912541/5000000000) (-6921650003/10000000000) (imul_py (-218968289/312500000) (-7006489837/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-42419917/5000000000) (42419917/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-902237179/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-88134347/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-3545912541/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6921650003/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-998892173/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2387127953/5000000000) := imul_px (-998892173/2000000000) (-2387127953/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-245361223/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1171710063/2500000000) := imul_px (-245361223/500000000) (-1171710063/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1001107827/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2612872047/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-245361223/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1171710063/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp38 rp39 h1 h2
  have hx3r : (80748003217037583/5000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (186470759592655207267/11520000000000000000) := imul_nn (80748003217037583/5000000000000000) (186470759592655207267/11520000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (117401/32768) (118631/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (461/128) (615/32768) (by norm_num) hx3
  have hc3r : (-9043975327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4437882077/5000000000) := cos_encl2 _ (461/128) (isub (-9043975327/10000000000) (-4437882077/5000000000) (imul_py (-4480329419/5000000000) (-8959080643/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-83316489/10000000000) (83316489/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-575923413/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-266890787/625000000) := sin_encl2 _ (461/128) (iadd (-575923413/1250000000) (-266890787/625000000) (imul_py (-1109802719/2500000000) (-221921451/500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-42044107/2500000000) (42044107/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9043975327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4437882077/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-575923413/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-266890787/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5045321283/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-149511627/312500000) := imul_px (-5045321283/10000000000) (-149511627/312500000) hp3 hc3 (by norm_num)
  have hi3 : (-51406043/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2301827409/10000000000) := imul_px (-51406043/200000000) (-2301827409/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-9945537/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (44137203/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-747752661/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-6988667661/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4r : (101892635542243413/5000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (11764995039805667587/576000000000000000) := imul_nn (101892635542243413/5000000000000000) (11764995039805667587/576000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1602963/1048576) (1652333/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3179/2048) (24685/1048576) (by norm_num) hx4
  have hc4r : (-49933711/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (210432847/5000000000) := cos_encl2 _ (3179/2048) (isub (-49933711/10000000000) (210432847/5000000000) (imul_nn (185440291/10000000000) (46372923/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-117687001/5000000000) (117687001/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4995571113/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5001323119/5000000000) := sin_encl2 _ (3179/2048) (iadd (4995571113/5000000000) (5001323119/5000000000) (imul_nn (999550897/1000000000) (4999139747/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-545843/1250000000) (545843/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-49933711/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (210432847/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4995571113/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5001323119/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-23908351/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (201511247/10000000000) := imul_px (-23908351/10000000000) (201511247/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (572619681/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4789284893/10000000000) := imul_nn (572619681/1250000000) (4789284893/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (-63690499/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (642883277/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1448284581/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-137461423/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp42 rp43 h1 h2
  have hx5r : (236587373127675549/10000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (27317472519132815767/1152000000000000000) := imul_nn (236587373127675549/10000000000000000) (27317472519132815767/1152000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2521395/524288) (2549965/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (9905/2048) (14285/524288) (by norm_num) hx5
  have hc5r : (241589801/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (376890351/2500000000) := cos_encl2 _ (9905/2048) (isub (241589801/2500000000) (376890351/2500000000) (imul_nn (123673069/1000000000) (618594959/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-135185743/5000000000) (135185743/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9956882001/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977156107/2000000000) := sin_encl2 _ (9905/2048) (iadd (-9956882001/10000000000) (-1977156107/2000000000) (imul_py (-1240396617/1250000000) (-6199681/6250000) pt9.2 hd5.1 (by norm_num)) (imul_px (-6741813/2000000000) (6741813/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (241589801/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (376890351/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9956882001/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1977156107/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (48851487/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (641131813/10000000000) := imul_nn (48851487/1250000000) (641131813/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-4234437009/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-999493931/2500000000) := imul_px (-4234437009/10000000000) (-999493931/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (327121397/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (128401509/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7131006171/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1549339623/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp44 rp45 h1 h2
  have hx6r : (263388641976386787/10000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (60824141998127304337/2304000000000000000) := imul_nn (263388641976386787/10000000000000000) (60824141998127304337/2304000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (39519/32768) (41505/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (633/512) (993/32768) (by norm_num) hx6
  have hc6r : (2994914971/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3568915497/10000000000) := cos_encl2 _ (633/512) (isub (2994914971/10000000000) (3568915497/10000000000) (imul_nn (328116159/1000000000) (1641334439/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-286246619/10000000000) (286246619/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1868407019/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9545328001/10000000000) := sin_encl2 _ (633/512) (iadd (1868407019/2000000000) (9545328001/10000000000) (imul_nn (4720756473/5000000000) (188917003/200000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-99477851/10000000000) (99477851/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2994914971/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3568915497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1868407019/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9545328001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (546568069/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1377664907/10000000000) := imul_nn (546568069/5000000000) (1377664907/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1704909199/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (368466651/1000000000) := imul_nn (1704909199/5000000000) (368466651/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (284051507/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2661679997/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3721187773/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1256345991/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7r : (286048791910993713/10000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27523763944146389461/960000000000000000) := imul_nn (286048791910993713/10000000000000000) (27523763944146389461/960000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3640565/1048576) (3709707/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3589/1024) (34571/1048576) (by norm_num) hx7
  have hc7r : (-9464484767/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9225089463/10000000000) := cos_encl2 _ (3589/1024) (isub (-9464484767/10000000000) (-9225089463/10000000000) (imul_py (-467366361/500000000) (-934224701/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-117157547/10000000000) (117157547/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-3861692173/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-40542599/125000000) := sin_encl2 _ (3589/1024) (iadd (-3861692173/10000000000) (-40542599/125000000) (imul_py (-3553515703/10000000000) (-355158439/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-30817647/1000000000) (30817647/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-9464484767/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9225089463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-3861692173/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-40542599/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1683095659/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-3087470179/10000000000) := imul_px (-1683095659/5000000000) (-3087470179/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1373470927/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1085509823/10000000000) := imul_px (-1373470927/10000000000) (-1085509823/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (-1945933783/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (-212895091/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-50946587/100000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-719640361/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp48 rp49 h1 h2
  have hx8r : (305677906626798447/10000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (352949851194094835891/11520000000000000000) := imul_nn (305677906626798447/10000000000000000) (352949851194094835891/11520000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5699059/1048576) (5772813/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (11203/2048) (36877/1048576) (by norm_num) hx8
  have hc8r : (264549897/400000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7128880437/10000000000) := cos_encl2 _ (11203/2048) (isub (264549897/400000000) (7128880437/10000000000) (imul_nn (1373837721/2000000000) (6873439257/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-12772059/500000000) (12772059/500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7329151/9765625) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1754274933/2500000000) := sin_encl2 _ (11203/2048) (iadd (-7329151/9765625) (-1754274933/2500000000) (imul_py (-7263321059/10000000000) (-7258829297/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-48345913/2000000000) (48345913/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (264549897/400000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7128880437/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7329151/9765625) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1754274933/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2053332613/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (59046613/250000000) := imul_nn (2053332613/10000000000) (59046613/250000000) hp8 hc8 (by norm_num)
  have hi8 : (-310811651/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1089279557/5000000000) := imul_px (-310811651/1250000000) (-1089279557/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (10739883/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (968037169/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1895287977/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-5776760919/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp50 rp51 h1 h2
  have hx9r : (80748003217071687/2500000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (372941519185159861363/11520000000000000000) := imul_nn (80748003217071687/2500000000000000) (372941519185159861363/11520000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (926177/1048576) (1004063/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1885/2048) (38943/1048576) (by norm_num) hx9
  have hc9r : (2877595899/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3175254053/5000000000) := cos_encl2 _ (1885/2048) (isub (2877595899/5000000000) (3175254053/5000000000) (imul_nn (756345257/1250000000) (756867231/1250000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-147785129/5000000000) (147785129/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (772813779/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2045843577/2500000000) := sin_encl2 _ (1885/2048) (iadd (772813779/1000000000) (2045843577/2500000000) (imul_nn (7953011757/10000000000) (7958500341/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-224873967/10000000000) (224873967/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2877595899/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3175254053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (772813779/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2045843577/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (836119087/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (395273141/2000000000) := imul_nn (836119087/5000000000) (395273141/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (561375167/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (509355789/2000000000) := imul_nn (561375167/2500000000) (509355789/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (444909251/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3912440043/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-133391281/250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1614990987/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp52 rp53 h1 h2
  have hx10r : (33848000866998717/1000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65137445931551635259/1920000000000000000) := imul_nn (33848000866998717/1000000000000000) (65137445931551635259/1920000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (2550211/1048576) (2632253/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (5061/2048) (41021/1048576) (by norm_num) hx10
  have hc10r : (-8078781261/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7586671413/10000000000) := cos_encl2 _ (5061/2048) (isub (-8078781261/10000000000) (-7586671413/10000000000) (imul_py (-7835724339/10000000000) (-1565945667/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-121528461/5000000000) (121528461/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2950855669/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6519543253/10000000000) := sin_encl2 _ (5061/2048) (iadd (2950855669/5000000000) (6519543253/10000000000) (imul_nn (6208250157/10000000000) (3106502217/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-306538819/10000000000) (306538819/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-8078781261/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7586671413/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2950855669/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6519543253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1188682953/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1038773871/5000000000) := imul_px (-1188682953/5000000000) (-1038773871/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (323227049/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1918524509/10000000000) := imul_nn (323227049/2000000000) (1918524509/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-298864451/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1834892301/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-743903199/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-262291493/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp54 rp55 h1 h2
  have hx11r : (176245302550611399/5000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (45222439815337478531/1280000000000000000) := imul_nn (176245302550611399/5000000000000000) (45222439815337478531/1280000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (4019149/1048576) (4104243/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (7933/2048) (42547/1048576) (by norm_num) hx11
  have hc11r : (-7709951739/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7161476647/10000000000) := cos_encl2 _ (7933/2048) (isub (-7709951739/10000000000) (-7161476647/10000000000) (imul_py (-7438776013/10000000000) (-7432652373/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_nx (-135587863/5000000000) (135587863/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-1746248607/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-796977693/1250000000) := sin_encl2 _ (7933/2048) (iadd (-1746248607/2500000000) (-796977693/1250000000) (imul_py (-835394849/1250000000) (-333882859/500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-75458909/2500000000) (75458909/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-7709951739/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-7161476647/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-1746248607/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-796977693/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1078405333/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-464685363/2500000000) := imul_px (-1078405333/5000000000) (-464685363/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (-1954008403/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-1654826843/10000000000) := imul_px (-1954008403/10000000000) (-1654826843/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-172158723/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-23849151/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-2836762199/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-741571077/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_nx (10434003/10000000000) (1291190423/10000000000) hM hS11 (by norm_num)
  have e2 := imul_px (-41796194299/5000000000) (-43604379327/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-11862458663/5000000000) (-5111538993/2500000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-107306871921/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-15689836219/2500000000) := iadd (-107306871921/10000000000) (-15689836219/2500000000) (iadd (-16716390919/2000000000) (-5289148613/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-20292372591/5000000000) (-350582519/10000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (162218673/1250000000) (1329732281/5000000000) hM hI11 (by norm_num)
  have f3 := icmul (-21494092433/10000000000) (-18203095273/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (-25041114471/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (1984576053/1000000000) := isub (-25041114471/10000000000) (1984576053/1000000000) (isub (-2702763109/625000000) (-1648331903/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (162639877/2000000000) (202201/2000000) hM hr11 (by norm_num)
  have u2 := imul_px (-1799369077/625000000) (-760186081/312500000) hT hi11 (by norm_num)
  have hY := iadd (-27976705847/10000000000) (-2914368699/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6355589319/2000000000) (-1707718709/625000000) hT hr11 (by norm_num)
  have v2 := imul_nx (723986743/10000000000) (915941439/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-16346944017/5000000000) (-28047486087/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-135842232829/625000000) (-2768927/12800) hm hsq (by norm_num)
  have hwi := imul_nn (147/160) (9208604601/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (50260931567/1250000000) (93755512531/2000000000) hw hr11 (by norm_num)
  have g2 := imul_px (-719747631/2000000000) (-760186081/5000000000) hwi hi11 (by norm_num)
  have hZ := iadd (398488714381/10000000000) (467257190493/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-158889733/400000000) (-1707718709/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_nx (357976150461/10000000000) (424698983089/10000000000) hw hi11 (by norm_num)
  have hZI := isub (-214335613207/5000000000) (-35968386917/1000000000) g3 g4 (by norm_num)
  have hPR2 : (-92630543229/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-45231164751/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-178311009/125000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (33467826751/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (45231164751/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (45231164751/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 11 σ t (17/32) (9/16) (169733/11520) (4693321/16777216) (45231164751/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (169733/11520) ≤ t) (h4 : t ≤ (85061/5760)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (169733/11520) ≤ t ∧ t ≤ (85061/5760) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (6536108355434617959/640000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (29479896162842550437/2880000000000000000) := imul_nn (6536108355434617959/640000000000000000) (29479896162842550437/2880000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4120361/1048576) (4145367/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1009/256) (12503/1048576) (by norm_num) hx2
  have hc2r : (-7053924697/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6882388229/10000000000) := cos_encl2 _ (1009/256) (isub (-7053924697/10000000000) (-6882388229/10000000000) (imul_py (-139368083/200000000) (-870988597/1250000000) pt56.1 hd2.1 (by norm_num)) (imul_nx (-85520547/10000000000) (85520547/10000000000) pt56.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7255351887/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1417732489/2000000000) := sin_encl2 _ (1009/256) (iadd (-7255351887/10000000000) (-1417732489/2000000000) (imul_py (-7172262099/10000000000) (-7171752233/10000000000) pt56.2 hd2.1 (by norm_num)) (imul_nx (-20772447/2500000000) (20772447/2500000000) pt56.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7053924697/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6882388229/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7255351887/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1417732489/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1246969791/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-595287689/1250000000) := imul_px (-1246969791/2500000000) (-595287689/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-5130309729/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-613129243/1250000000) := imul_px (-5130309729/10000000000) (-613129243/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (1253030209/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (654712311/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5130309729/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-613129243/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (93235379796173061737/5760000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (93449059886473723939/5760000000000000000) := imul_nn (93235379796173061737/5760000000000000000) (93449059886473723939/5760000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (3795757/1048576) (3835091/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1863/512) (19667/1048576) (by norm_num) hx3
  have hc3r : (-4439615311/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8698805571/10000000000) := cos_encl2 _ (1863/512) (isub (-4439615311/5000000000) (-8698805571/10000000000) (imul_py (-70318329/80000000) (-2197061267/2500000000) pt57.1 hd3.1 (by norm_num)) (imul_nx (-89439497/10000000000) (89439497/10000000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2466731643/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4602903413/10000000000) := sin_encl2 _ (1863/512) (iadd (-2466731643/5000000000) (-4602903413/10000000000) (imul_py (-476860273/1000000000) (-4767763969/10000000000) pt57.2 hd3.1 (by norm_num)) (imul_nx (-41215139/2500000000) (41215139/2500000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4439615311/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8698805571/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2466731643/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4602903413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2563213843/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1213190103/2500000000) := imul_px (-2563213843/5000000000) (-1213190103/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-712084297/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2567799369/10000000000) := imul_px (-712084297/2500000000) (-2567799369/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2286137/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (96234519/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-7978646917/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-7472833313/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39216650132634016369/1920000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (5895979232564733379/288000000000000000) := imul_nn (39216650132634016369/1920000000000000000) (5895979232564733379/288000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (826091/524288) (850709/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (3275/2048) (12309/524288) (by norm_num) hx4
  have hc4r : (-16184099/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-48450373/10000000000) := cos_encl2 _ (3275/2048) (isub (-16184099/312500000) (-48450373/10000000000) (imul_py (-283209797/10000000000) (-8847867/312500000) pt58.1 hd4.1 (by norm_num)) (imul_px (-234681371/10000000000) (234681371/10000000000) pt58.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9986584859/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10002637881/10000000000) := sin_encl2 _ (3275/2048) (iadd (9986584859/10000000000) (10002637881/10000000000) (imul_nn (9993233933/10000000000) (9995988807/10000000000) pt58.2 hd4.1 (by norm_num)) (imul_nx (-3324537/5000000000) (3324537/5000000000) pt58.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-16184099/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-48450373/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9986584859/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10002637881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-129472823/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-2319811/1000000000) := imul_px (-129472823/5000000000) (-2319811/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4781591699/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (5001320133/10000000000) := imul_nn (4781591699/10000000000) (5001320133/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (-23328281/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (180869983/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1598527609/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-123575659/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91058241730339578137/3840000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (13690039826963268439/576000000000000000) := imul_nn (91058241730339578137/3840000000000000000) (13690039826963268439/576000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2549807/524288) (2578385/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (313/64) (14289/524288) (by norm_num) hx5
  have hc5r : (188007031/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2041161591/10000000000) := cos_encl2 _ (313/64) (isub (188007031/1250000000) (2041161591/10000000000) (imul_nn (177227969/1000000000) (1772938149/10000000000) pt59.1 hd5.1 (by norm_num)) (imul_nx (-134111721/5000000000) (134111721/5000000000) pt59.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9889899509/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9789604729/10000000000) := sin_encl2 _ (313/64) (iadd (-9889899509/10000000000) (-9789604729/10000000000) (imul_py (-9841579667/10000000000) (-9837924571/10000000000) pt59.2 hd5.1 (by norm_num)) (imul_px (-24159921/5000000000) (24159921/5000000000) pt59.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (188007031/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2041161591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9889899509/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9789604729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (6396407/100000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (912835569/10000000000) := imul_nn (6396407/100000000) (912835569/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-884579847/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-832658969/2000000000) := imul_px (-884579847/2000000000) (-832658969/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (66597051/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (254915107/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7619954453/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-265392321/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (304120709990326928693/11520000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (30481770442416658129/1152000000000000000) := imul_nn (304120709990326928693/11520000000000000000) (30481770442416658129/1152000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (664071/524288) (695801/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (83/64) (15865/524288) (by norm_num) hx6
  have hc6r : (1206264361/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2996405529/10000000000) := cos_encl2 _ (83/64) (isub (1206264361/5000000000) (2996405529/10000000000) (imul_nn (2703847881/10000000000) (270508637/1000000000) pt60.1 hd6.1 (by norm_num)) (imul_px (-291319159/10000000000) (291319159/10000000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9540911661/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2427257907/2500000000) := sin_encl2 _ (83/64) (iadd (9540911661/10000000000) (2427257907/2500000000) (imul_nn (150355747/156250000) (9627175481/10000000000) pt60.2 hd6.1 (by norm_num)) (imul_px (-81856147/10000000000) (81856147/10000000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1206264361/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2996405529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9540911661/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2427257907/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (931278309/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1223277837/10000000000) := imul_nn (931278309/10000000000) (1223277837/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (23018493/62500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1981848433/5000000000) := imul_nn (23018493/62500000) (1981848433/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1197666513/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (624463343/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3936995573/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2671111159/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (330285167329446910807/11520000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13793421932405814037/480000000000000000) := imul_nn (330285167329446910807/11520000000000000000) (13793421932405814037/480000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3709697/1048576) (3778815/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (7313/2048) (34559/1048576) (by norm_num) hx7
  have hc7r : (-923011087/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-559428879/625000000) := cos_encl2 _ (7313/2048) (isub (-923011087/1000000000) (-559428879/625000000) (imul_py (-2273238933/2500000000) (-4544008601/5000000000) pt61.1 hd7.1 (by norm_num)) (imul_nx (-68577569/5000000000) (68577569/5000000000) pt61.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-892238957/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-964890693/2500000000) := sin_encl2 _ (7313/2048) (iadd (-892238957/2000000000) (-964890693/2500000000) (imul_py (-416150887/1000000000) (-4159248687/10000000000) pt61.2 hd7.1 (by norm_num)) (imul_nx (-59937183/2000000000) (59937183/2000000000) pt61.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-923011087/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-559428879/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-892238957/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-964890693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-3488655309/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-3183510741/10000000000) := imul_px (-3488655309/10000000000) (-3183510741/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-843086887/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1372712421/10000000000) := imul_px (-843086887/5000000000) (-1372712421/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (-572747199/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (-685657369/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5623169347/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-202191179/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (352949851193784903433/11520000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (176879376976904319347/5760000000000000000) := imul_nn (352949851193784903433/11520000000000000000) (176879376976904319347/5760000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5772687/1048576) (5846641/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (11347/2048) (36977/1048576) (by norm_num) hx8
  have hc8r : (7123684419/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3802604759/5000000000) := cos_encl2 _ (11347/2048) (isub (7123684419/10000000000) (3802604759/5000000000) (imul_nn (368107837/500000000) (7366737197/10000000000) pt62.1 hd8.1 (by norm_num)) (imul_nx (-238472321/10000000000) (238472321/10000000000) pt62.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-877783029/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6498498019/10000000000) := sin_encl2 _ (11347/2048) (iadd (-877783029/1250000000) (-6498498019/10000000000) (imul_py (-6762483499/10000000000) (-211196211/312500000) pt62.2 hd8.1 (by norm_num)) (imul_px (-259780733/10000000000) (259780733/10000000000) pt62.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (7123684419/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (3802604759/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-877783029/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6498498019/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2360140907/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2688848699/10000000000) := imul_nn (2360140907/10000000000) (2688848699/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2482746333/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2153011013/10000000000) := imul_px (-2482746333/10000000000) (-2153011013/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (69152111/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (200319133/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-50661973/62500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-6196834593/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (93235379796212439793/2880000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (186898119772871998771/5760000000000000000) := imul_nn (93235379796212439793/2880000000000000000) (186898119772871998771/5760000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (1003975/1048576) (1081913/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2037/2048) (38969/1048576) (by norm_num) hx9
  have hc9r : (513273973/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5759780143/10000000000) := cos_encl2 _ (2037/2048) (isub (513273973/1000000000) (5759780143/10000000000) (imul_nn (544437877/1000000000) (5448141103/10000000000) pt63.1 hd9.1 (by norm_num)) (imul_px (-60867/1953125) (60867/1953125) pt63.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (4088652181/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8588041739/10000000000) := sin_encl2 _ (2037/2048) (iadd (4088652181/5000000000) (8588041739/10000000000) (imul_nn (261868051/312500000) (8385568469/10000000000) pt63.2 hd9.1 (by norm_num)) (imul_px (-20247327/1000000000) (20247327/1000000000) pt63.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (513273973/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5759780143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (4088652181/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (8588041739/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1597377861/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (191992763/1000000000) := imul_nn (1597377861/10000000000) (191992763/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (79527733/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (572536389/2000000000) := imul_nn (79527733/312500000) (572536389/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (416632493/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (49038987/125000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-43445533/78125000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-416769081/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (39082467558899953963/1152000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32643365099207070203/960000000000000000) := imul_nn (39082467558899953963/1152000000000000000) (32643365099207070203/960000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (657935/262144) (678385/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1305/512) (10225/262144) (by norm_num) hx10
  have hc10r : (-1702379931/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8069779651/10000000000) := cos_encl2 _ (1305/512) (isub (-1702379931/2000000000) (-8069779651/10000000000) (imul_py (-8293994299/10000000000) (-8287685007/10000000000) pt64.1 hd10.1 (by norm_num)) (imul_px (-54476339/2500000000) (54476339/2500000000) pt64.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1051760247/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (59100701/100000000) := sin_encl2 _ (1305/512) (iadd (1051760247/2000000000) (59100701/100000000) (imul_nn (2791155401/5000000000) (5586560533/10000000000) pt64.2 hd10.1 (by norm_num)) (imul_nx (-323509567/10000000000) (323509567/10000000000) pt64.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-1702379931/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8069779651/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1051760247/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (59100701/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-2691700263/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2374714571/10000000000) := imul_px (-2691700263/10000000000) (-2374714571/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1547520807/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1868929133/10000000000) := imul_nn (1547520807/10000000000) (1868929133/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-1025170291/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1548404389/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-4013507417/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-293044703/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (203500979168863432561/5760000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (22663041088842012227/640000000000000000) := imul_nn (203500979168863432561/5760000000000000000) (22663041088842012227/640000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (4104229/1048576) (4189147/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (8099/2048) (42459/1048576) (by norm_num) hx11
  have hc11r : (-895919923/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6573496163/10000000000) := cos_encl2 _ (8099/2048) (isub (-895919923/1250000000) (-6573496163/10000000000) (imul_py (-6873245129/10000000000) (-3433805209/5000000000) pt65.1 hd11.1 (by norm_num)) (imul_nx (-58822851/2000000000) (58822851/2000000000) pt65.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-7541816601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3489619137/5000000000) := sin_encl2 _ (8099/2048) (iadd (-7541816601/10000000000) (-3489619137/5000000000) (imul_py (-7263504761/10000000000) (-3628775057/5000000000) pt65.2 hd11.1 (by norm_num)) (imul_nx (-1739449/62500000) (1739449/62500000) pt65.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-895919923/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-6573496163/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-7541816601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3489619137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-2161041039/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1838892383/10000000000) := imul_px (-2161041039/10000000000) (-1838892383/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-284243023/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-976198037/5000000000) := imul_px (-284243023/1250000000) (-976198037/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-318621133/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-145243997/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-6287451601/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-3417619589/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (421770660388307564179/11520000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (211368644537693027473/5760000000000000000) := imul_nn (421770660388307564179/11520000000000000000) (211368644537693027473/5760000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (85133/16384) (86515/16384) hx12r (by norm_num)
  have hd12 := dtrig _ (1341/256) (691/16384) (by norm_num) hx12
  have hc12r : (4650620383/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2692306611/5000000000) := cos_encl2 _ (1341/256) (isub (4650620383/10000000000) (2692306611/5000000000) (imul_nn (5015384531/10000000000) (2509924537/5000000000) pt66.1 hd12.1 (by norm_num)) (imul_nx (-91191037/2500000000) (91191037/2500000000) pt66.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-8860477407/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-263417443/312500000) := sin_encl2 _ (1341/256) (iadd (-8860477407/10000000000) (-263417443/312500000) (imul_py (-8648763801/10000000000) (-4320535891/5000000000) pt66.2 hd12.1 (by norm_num)) (imul_px (-105856803/5000000000) (105856803/5000000000) pt66.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (4650620383/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (2692306611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-8860477407/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-263417443/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (1242211641/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (777202441/5000000000) := imul_nn (1242211641/10000000000) (777202441/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-2557801047/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-2251537643/10000000000) := imul_px (-2557801047/10000000000) (-2251537643/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1943999689/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (157989611/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-1105656581/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-354322327/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_nx (-157989611/2500000000) (194399969/2000000000) hM hS12 (by norm_num)
  have e2 := imul_px (-130622575607/10000000000) (-83528043789/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (3726634923/2500000000) (2331607323/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-116347994359/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-798789817/125000000) := iadd (-116347994359/10000000000) (-798789817/125000000) (iadd (-131254534051/10000000000) (-10319505493/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7177020727/2500000000) (1866493653/1000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (664354363/2500000000) (1105656581/2500000000) hM hI12 (by norm_num)
  have f3 := icmul (-7673403141/2500000000) (-6754612929/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-1528064379/2500000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (23350565821/5000000000) := isub (-1528064379/2500000000) (23350565821/5000000000) (isub (-2070669327/625000000) (8003759539/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-777202441/10000000000) (-291143353/5000000000) hM hr12 (by norm_num)
  have u2 := imul_px (-1510896631/400000000) (-8293407959/2500000000) hT hi12 (by norm_num)
  have hY := iadd (-4818702277/1250000000) (-16877959271/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (18302457331/10000000000) (5738682017/2500000000) hT hr12 (by norm_num)
  have v2 := imul_nx (105540827/1000000000) (319725131/2500000000) hM hi12 (by norm_num)
  have hYI := isub (17023556807/10000000000) (10949659899/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2183457067721/10000000000) (-2173182756513/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (4614854601/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-339397632571/10000000000) (-33744411477/1250000000) hw hr12 (by norm_num)
  have g2 := imul_px (-2360775987/10000000000) (0) hwi hi12 (by norm_num)
  have hZ := iadd (-170879204279/5000000000) (-33744411477/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (286934101/2000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (24465013907/500000000) (55848487739/1000000000) hw hi12 (by norm_num)
  have hZI := isub (-55848487739/1000000000) (-97573121527/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-10184335737/1000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-23251532889/5000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1047014231/500000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (34801397631/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (23251532889/5000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (23251532889/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 12 σ t (1/2) (17/32) (85061/5760) (151349/524288) (23251532889/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (169733/11520) ≤ t) (h4 : t ≤ (85061/5760)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (169733/11520) ≤ t ∧ t ≤ (85061/5760) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp36 rp37 h1 h2
  have hx2r : (6536108355434617959/640000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (29479896162842550437/2880000000000000000) := imul_nn (6536108355434617959/640000000000000000) (29479896162842550437/2880000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4120361/1048576) (4145367/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1009/256) (12503/1048576) (by norm_num) hx2
  have hc2r : (-7053924697/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6882388229/10000000000) := cos_encl2 _ (1009/256) (isub (-7053924697/10000000000) (-6882388229/10000000000) (imul_py (-139368083/200000000) (-870988597/1250000000) pt56.1 hd2.1 (by norm_num)) (imul_nx (-85520547/10000000000) (85520547/10000000000) pt56.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7255351887/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1417732489/2000000000) := sin_encl2 _ (1009/256) (iadd (-7255351887/10000000000) (-1417732489/2000000000) (imul_py (-7172262099/10000000000) (-7171752233/10000000000) pt56.2 hd2.1 (by norm_num)) (imul_nx (-20772447/2500000000) (20772447/2500000000) pt56.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7053924697/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6882388229/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7255351887/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1417732489/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-610124887/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4660255021/10000000000) := imul_px (-610124887/1250000000) (-4660255021/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1004075533/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2399964493/5000000000) := imul_px (-1004075533/2000000000) (-2399964493/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (639875113/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5339744979/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1004075533/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2399964493/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp38 rp39 h1 h2
  have hx3r : (93235379796173061737/5760000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (93449059886473723939/5760000000000000000) := imul_nn (93235379796173061737/5760000000000000000) (93449059886473723939/5760000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (3795757/1048576) (3835091/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1863/512) (19667/1048576) (by norm_num) hx3
  have hc3r : (-4439615311/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8698805571/10000000000) := cos_encl2 _ (1863/512) (isub (-4439615311/5000000000) (-8698805571/10000000000) (imul_py (-70318329/80000000) (-2197061267/2500000000) pt57.1 hd3.1 (by norm_num)) (imul_nx (-89439497/10000000000) (89439497/10000000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2466731643/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4602903413/10000000000) := sin_encl2 _ (1863/512) (iadd (-2466731643/5000000000) (-4602903413/10000000000) (imul_py (-476860273/1000000000) (-4767763969/10000000000) pt57.2 hd3.1 (by norm_num)) (imul_nx (-41215139/2500000000) (41215139/2500000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4439615311/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8698805571/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2466731643/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4602903413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2476707953/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-937796941/2000000000) := imul_px (-2476707953/5000000000) (-937796941/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2752208671/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2481138763/10000000000) := imul_px (-2752208671/10000000000) (-2481138763/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (82792499/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (325380137/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-242893323/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-7281067749/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4r : (39216650132634016369/1920000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (5895979232564733379/288000000000000000) := imul_nn (39216650132634016369/1920000000000000000) (5895979232564733379/288000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (826091/524288) (850709/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (3275/2048) (12309/524288) (by norm_num) hx4
  have hc4r : (-16184099/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-48450373/10000000000) := cos_encl2 _ (3275/2048) (isub (-16184099/312500000) (-48450373/10000000000) (imul_py (-283209797/10000000000) (-8847867/312500000) pt58.1 hd4.1 (by norm_num)) (imul_px (-234681371/10000000000) (234681371/10000000000) pt58.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9986584859/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10002637881/10000000000) := sin_encl2 _ (3275/2048) (iadd (9986584859/10000000000) (10002637881/10000000000) (imul_nn (9993233933/10000000000) (9995988807/10000000000) pt58.2 hd4.1 (by norm_num)) (imul_nx (-3324537/5000000000) (3324537/5000000000) pt58.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-16184099/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-48450373/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9986584859/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10002637881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-247967217/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-11107293/5000000000) := imul_px (-247967217/10000000000) (-11107293/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2289433943/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1197320223/2500000000) := imul_nn (2289433943/5000000000) (1197320223/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (-82382219/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (78568211/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-63874369/200000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2491786857/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp42 rp43 h1 h2
  have hx5r : (91058241730339578137/3840000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (13690039826963268439/576000000000000000) := imul_nn (91058241730339578137/3840000000000000000) (13690039826963268439/576000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2549807/524288) (2578385/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (313/64) (14289/524288) (by norm_num) hx5
  have hc5r : (188007031/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2041161591/10000000000) := cos_encl2 _ (313/64) (isub (188007031/1250000000) (2041161591/10000000000) (imul_nn (177227969/1000000000) (1772938149/10000000000) pt59.1 hd5.1 (by norm_num)) (imul_nx (-134111721/5000000000) (134111721/5000000000) pt59.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9889899509/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9789604729/10000000000) := sin_encl2 _ (313/64) (iadd (-9889899509/10000000000) (-9789604729/10000000000) (imul_py (-9841579667/10000000000) (-9837924571/10000000000) pt59.2 hd5.1 (by norm_num)) (imul_px (-24159921/5000000000) (24159921/5000000000) pt59.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (188007031/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2041161591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9889899509/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9789604729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (304132807/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (868059919/10000000000) := imul_nn (304132807/5000000000) (868059919/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1051487717/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-3959080613/10000000000) := imul_px (-1051487717/2500000000) (-3959080613/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (105176679/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1496605607/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-3699834659/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-645086747/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp44 rp45 h1 h2
  have hx6r : (304120709990326928693/11520000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (30481770442416658129/1152000000000000000) := imul_nn (304120709990326928693/11520000000000000000) (30481770442416658129/1152000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (664071/524288) (695801/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (83/64) (15865/524288) (by norm_num) hx6
  have hc6r : (1206264361/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2996405529/10000000000) := cos_encl2 _ (83/64) (isub (1206264361/5000000000) (2996405529/10000000000) (imul_nn (2703847881/10000000000) (270508637/1000000000) pt60.1 hd6.1 (by norm_num)) (imul_px (-291319159/10000000000) (291319159/10000000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9540911661/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2427257907/2500000000) := sin_encl2 _ (83/64) (iadd (9540911661/10000000000) (2427257907/2500000000) (imul_nn (150355747/156250000) (9627175481/10000000000) pt60.2 hd6.1 (by norm_num)) (imul_px (-81856147/10000000000) (81856147/10000000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1206264361/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2996405529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9540911661/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2427257907/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (880566679/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1156665869/10000000000) := imul_nn (880566679/10000000000) (1156665869/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (139296313/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (234241189/625000000) := imul_nn (139296313/400000000) (234241189/625000000) hp6 hs6 (by norm_num)
  have hS6 : (703225037/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (663317869/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3917261493/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1351504223/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7r : (330285167329446910807/11520000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13793421932405814037/480000000000000000) := imul_nn (330285167329446910807/11520000000000000000) (13793421932405814037/480000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3709697/1048576) (3778815/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (7313/2048) (34559/1048576) (by norm_num) hx7
  have hc7r : (-923011087/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-559428879/625000000) := cos_encl2 _ (7313/2048) (isub (-923011087/1000000000) (-559428879/625000000) (imul_py (-2273238933/2500000000) (-4544008601/5000000000) pt61.1 hd7.1 (by norm_num)) (imul_nx (-68577569/5000000000) (68577569/5000000000) pt61.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-892238957/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-964890693/2500000000) := sin_encl2 _ (7313/2048) (iadd (-892238957/2000000000) (-964890693/2500000000) (imul_py (-416150887/1000000000) (-4159248687/10000000000) pt61.2 hd7.1 (by norm_num)) (imul_nx (-59937183/2000000000) (59937183/2000000000) pt61.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-923011087/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-559428879/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-892238957/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-964890693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1641416297/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-74892281/250000000) := imul_px (-1641416297/5000000000) (-74892281/250000000) hp7 hc7 (by norm_num)
  have hi7 : (-793346681/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-16146571/125000000) := imul_px (-793346681/5000000000) (-16146571/125000000) hp7 hs7 (by norm_num)
  have hS7 : (-46909563/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (-85604941/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1100790971/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1997367063/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp48 rp49 h1 h2
  have hx8r : (352949851193784903433/11520000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (176879376976904319347/5760000000000000000) := imul_nn (352949851193784903433/11520000000000000000) (176879376976904319347/5760000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5772687/1048576) (5846641/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (11347/2048) (36977/1048576) (by norm_num) hx8
  have hc8r : (7123684419/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3802604759/5000000000) := cos_encl2 _ (11347/2048) (isub (7123684419/10000000000) (3802604759/5000000000) (imul_nn (368107837/500000000) (7366737197/10000000000) pt62.1 hd8.1 (by norm_num)) (imul_nx (-238472321/10000000000) (238472321/10000000000) pt62.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-877783029/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6498498019/10000000000) := sin_encl2 _ (11347/2048) (iadd (-877783029/1250000000) (-6498498019/10000000000) (imul_py (-6762483499/10000000000) (-211196211/312500000) pt62.2 hd8.1 (by norm_num)) (imul_px (-259780733/10000000000) (259780733/10000000000) pt62.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (7123684419/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (3802604759/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-877783029/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6498498019/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2211649857/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2519676783/10000000000) := imul_nn (2211649857/10000000000) (2519676783/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1163270789/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-403510357/2000000000) := imul_px (-1163270789/5000000000) (-403510357/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (335267337/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2177257019/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-7830496433/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-6012285911/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp50 rp51 h1 h2
  have hx9r : (93235379796212439793/2880000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (186898119772871998771/5760000000000000000) := imul_nn (93235379796212439793/2880000000000000000) (186898119772871998771/5760000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (1003975/1048576) (1081913/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2037/2048) (38969/1048576) (by norm_num) hx9
  have hc9r : (513273973/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5759780143/10000000000) := cos_encl2 _ (2037/2048) (isub (513273973/1000000000) (5759780143/10000000000) (imul_nn (544437877/1000000000) (5448141103/10000000000) pt63.1 hd9.1 (by norm_num)) (imul_px (-60867/1953125) (60867/1953125) pt63.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (4088652181/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8588041739/10000000000) := sin_encl2 _ (2037/2048) (iadd (4088652181/5000000000) (8588041739/10000000000) (imul_nn (261868051/312500000) (8385568469/10000000000) pt63.2 hd9.1 (by norm_num)) (imul_px (-20247327/1000000000) (20247327/1000000000) pt63.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (513273973/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5759780143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (4088652181/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (8588041739/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (745688729/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (224065377/1250000000) := imul_nn (745688729/5000000000) (224065377/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (118800563/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2672717031/10000000000) := imul_nn (118800563/500000000) (2672717031/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (365328959/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (793956007/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5454485173/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-41744611/125000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp52 rp53 h1 h2
  have hx10r : (39082467558899953963/1152000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32643365099207070203/960000000000000000) := imul_nn (39082467558899953963/1152000000000000000) (32643365099207070203/960000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (657935/262144) (678385/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1305/512) (10225/262144) (by norm_num) hx10
  have hc10r : (-1702379931/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8069779651/10000000000) := cos_encl2 _ (1305/512) (isub (-1702379931/2000000000) (-8069779651/10000000000) (imul_py (-8293994299/10000000000) (-8287685007/10000000000) pt64.1 hd10.1 (by norm_num)) (imul_px (-54476339/2500000000) (54476339/2500000000) pt64.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1051760247/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (59100701/100000000) := sin_encl2 _ (1305/512) (iadd (1051760247/2000000000) (59100701/100000000) (imul_nn (2791155401/5000000000) (5586560533/10000000000) pt64.2 hd10.1 (by norm_num)) (imul_nx (-323509567/10000000000) (323509567/10000000000) pt64.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-1702379931/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8069779651/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1051760247/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (59100701/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1252410443/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2209842971/10000000000) := imul_px (-1252410443/5000000000) (-2209842971/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1440079587/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (869586557/5000000000) := imul_nn (1440079587/10000000000) (869586557/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (-678176091/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (219992133/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-2007202793/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-800197883/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp54 rp55 h1 h2
  have hx11r : (203500979168863432561/5760000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (22663041088842012227/640000000000000000) := imul_nn (203500979168863432561/5760000000000000000) (22663041088842012227/640000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (4104229/1048576) (4189147/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (8099/2048) (42459/1048576) (by norm_num) hx11
  have hc11r : (-895919923/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6573496163/10000000000) := cos_encl2 _ (8099/2048) (isub (-895919923/1250000000) (-6573496163/10000000000) (imul_py (-6873245129/10000000000) (-3433805209/5000000000) pt65.1 hd11.1 (by norm_num)) (imul_nx (-58822851/2000000000) (58822851/2000000000) pt65.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-7541816601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3489619137/5000000000) := sin_encl2 _ (8099/2048) (iadd (-7541816601/10000000000) (-3489619137/5000000000) (imul_py (-7263504761/10000000000) (-3628775057/5000000000) pt65.2 hd11.1 (by norm_num)) (imul_nx (-1739449/62500000) (1739449/62500000) pt65.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-895919923/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-6573496163/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-7541816601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3489619137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-125313991/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-213266593/1250000000) := imul_px (-125313991/625000000) (-213266593/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (-421955183/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-905720993/5000000000) := imul_px (-421955183/2000000000) (-905720993/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-2683199947/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (336277/62500000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-6124181501/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-426479719/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_nx (-1008831/400000000) (157218747/1250000000) hM hS11 (by norm_num)
  have e2 := imul_px (-45219531481/5000000000) (-50269223711/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-1378453901/625000000) (-2345932523/1250000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-112519546153/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-67778933919/10000000000) := iadd (-112519546153/10000000000) (-67778933919/10000000000) (iadd (-90464283737/10000000000) (-9802294747/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-619128881/156250000) (198639291/2500000000) hT hS11 (by norm_num)
  have f2 := imul_nx (186584877/1250000000) (2870710079/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (-4641507013/2000000000) (-9962930923/5000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (-22569096617/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (22509413213/10000000000) := isub (-22569096617/10000000000) (22509413213/10000000000) (isub (-42494958463/10000000000) (-174530463/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (29857323/400000000) (939854933/10000000000) hM hr11 (by norm_num)
  have u2 := imul_px (-31156189081/10000000000) (-26689364809/10000000000) hT hi11 (by norm_num)
  have hY := iadd (-15204878003/5000000000) (-6437377469/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-29609259413/10000000000) (-25137762937/10000000000) hT hr11 (by norm_num)
  have v2 := imul_nx (198126467/2500000000) (988957461/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-15299108437/5000000000) (-5186053761/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2183437536471/10000000000) (-2173163225263/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (46043023/50000000) (18459418403/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (370770493667/10000000000) (54723054359/1250000000) hw hr11 (by norm_num)
  have g2 := imul_px (-973630909/2500000000) (-16680853/100000000) hwi hi11 (by norm_num)
  have hZ := iadd (366875970031/10000000000) (109029087393/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3701157427/10000000000) (-1571110183/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_nx (393655910867/10000000000) (115164098159/2500000000) hw hi11 (by norm_num)
  have hZI := isub (-464357550063/10000000000) (-7904540421/200000000) g3 g4 (by norm_num)
  have hPR2 : (-48432713903/5000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-3079384011/625000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-13121822443/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (2175898597/625000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3079384011/625000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (3079384011/625000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 11 σ t (17/32) (9/16) (85061/5760) (4693321/16777216) (3079384011/625000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (147/10) ≤ t) (h4 : t ≤ (169733/11520)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/10) ≤ t ∧ t ≤ (169733/11520) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp67 rp68 h1 h2
  have hx2r : (50946317771087529/5000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (58824975199066018661/5760000000000000000) := imul_nn (50946317771087529/5000000000000000) (58824975199066018661/5760000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4095819/1048576) (4120757/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1003/256) (12469/1048576) (by norm_num) hx2
  have hc2r : (-902237179/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-88134347/125000000) := cos_encl2 _ (1003/256) (isub (-902237179/1250000000) (-88134347/125000000) (imul_py (-1783643703/2500000000) (-356703519/500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4166131/500000000) (4166131/500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-3545912541/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6921650003/10000000000) := sin_encl2 _ (1003/256) (iadd (-3545912541/5000000000) (-6921650003/10000000000) (imul_py (-218968289/312500000) (-7006489837/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-42419917/5000000000) (42419917/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-902237179/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-88134347/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-3545912541/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6921650003/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-977487943/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4671953509/10000000000) := imul_px (-977487943/2000000000) (-4671953509/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-4802072609/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-458641099/1000000000) := imul_px (-4802072609/10000000000) (-458641099/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (1022512057/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5328046491/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-4802072609/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-458641099/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp69 rp70 h1 h2
  have hx3r : (80748003217037583/5000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (186470759592655207267/11520000000000000000) := imul_nn (80748003217037583/5000000000000000) (186470759592655207267/11520000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (117401/32768) (118631/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (461/128) (615/32768) (by norm_num) hx3
  have hc3r : (-9043975327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4437882077/5000000000) := cos_encl2 _ (461/128) (isub (-9043975327/10000000000) (-4437882077/5000000000) (imul_py (-4480329419/5000000000) (-8959080643/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-83316489/10000000000) (83316489/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-575923413/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-266890787/625000000) := sin_encl2 _ (461/128) (iadd (-575923413/1250000000) (-266890787/625000000) (imul_py (-1109802719/2500000000) (-221921451/500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-42044107/2500000000) (42044107/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9043975327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4437882077/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-575923413/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-266890787/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2437523467/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2311452111/5000000000) := imul_px (-2437523467/5000000000) (-2311452111/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-620889281/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1112071501/5000000000) := imul_px (-620889281/2500000000) (-1112071501/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (237513351/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (705142269/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-7285629733/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-851319249/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp71 rp72 h1 h2
  have hx4r : (101892635542243413/5000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (11764995039805667587/576000000000000000) := imul_nn (101892635542243413/5000000000000000) (11764995039805667587/576000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1602963/1048576) (1652333/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3179/2048) (24685/1048576) (by norm_num) hx4
  have hc4r : (-49933711/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (210432847/5000000000) := cos_encl2 _ (3179/2048) (isub (-49933711/10000000000) (210432847/5000000000) (imul_nn (185440291/10000000000) (46372923/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-117687001/5000000000) (117687001/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4995571113/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5001323119/5000000000) := sin_encl2 _ (3179/2048) (iadd (4995571113/5000000000) (5001323119/5000000000) (imul_nn (999550897/1000000000) (4999139747/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-545843/1250000000) (545843/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-49933711/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (210432847/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4995571113/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5001323119/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-5723679/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (48241959/2500000000) := imul_px (-5723679/2500000000) (48241959/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2193369907/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4586235041/10000000000) := imul_nn (2193369907/5000000000) (4586235041/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (42923727/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (179622021/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2898889919/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2224318951/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp73 rp74 h1 h2
  have hx5r : (236587373127675549/10000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (27317472519132815767/1152000000000000000) := imul_nn (236587373127675549/10000000000000000) (27317472519132815767/1152000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2521395/524288) (2549965/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (9905/2048) (14285/524288) (by norm_num) hx5
  have hc5r : (241589801/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (376890351/2500000000) := cos_encl2 _ (9905/2048) (isub (241589801/2500000000) (376890351/2500000000) (imul_nn (123673069/1000000000) (618594959/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-135185743/5000000000) (135185743/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9956882001/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977156107/2000000000) := sin_encl2 _ (9905/2048) (iadd (-9956882001/10000000000) (-1977156107/2000000000) (imul_py (-1240396617/1250000000) (-6199681/6250000) pt9.2 hd5.1 (by norm_num)) (imul_px (-6741813/2000000000) (6741813/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (241589801/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (376890351/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9956882001/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1977156107/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (7432843/200000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (76210451/1250000000) := imul_nn (7432843/200000000) (76210451/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-100668333/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-3801870691/10000000000) := imul_px (-100668333/250000000) (-3801870691/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (117252157/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1507793713/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-6925623239/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3013094821/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp75 rp76 h1 h2
  have hx6r : (263388641976386787/10000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (60824141998127304337/2304000000000000000) := imul_nn (263388641976386787/10000000000000000) (60824141998127304337/2304000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (39519/32768) (41505/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (633/512) (993/32768) (by norm_num) hx6
  have hc6r : (2994914971/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3568915497/10000000000) := cos_encl2 _ (633/512) (isub (2994914971/10000000000) (3568915497/10000000000) (imul_nn (328116159/1000000000) (1641334439/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-286246619/10000000000) (286246619/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1868407019/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9545328001/10000000000) := sin_encl2 _ (633/512) (iadd (1868407019/2000000000) (9545328001/10000000000) (imul_nn (4720756473/5000000000) (188917003/200000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-99477851/10000000000) (99477851/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2994914971/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3568915497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1868407019/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9545328001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (206722161/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (260529179/2000000000) := imul_nn (206722161/2000000000) (260529179/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (3224141089/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3484022623/10000000000) := imul_nn (3224141089/10000000000) (3484022623/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (161987159/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (351304951/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-74029643/200000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2542167019/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp77 rp78 h1 h2
  have hx7r : (286048791910993713/10000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27523763944146389461/960000000000000000) := imul_nn (286048791910993713/10000000000000000) (27523763944146389461/960000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3640565/1048576) (3709707/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3589/1024) (34571/1048576) (by norm_num) hx7
  have hc7r : (-9464484767/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9225089463/10000000000) := cos_encl2 _ (3589/1024) (isub (-9464484767/10000000000) (-9225089463/10000000000) (imul_py (-467366361/500000000) (-934224701/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-117157547/10000000000) (117157547/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-3861692173/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-40542599/125000000) := sin_encl2 _ (3589/1024) (iadd (-3861692173/10000000000) (-40542599/125000000) (imul_py (-3553515703/10000000000) (-355158439/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-30817647/1000000000) (30817647/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-9464484767/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9225089463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-3861692173/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-40542599/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-791898567/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-145265823/500000000) := imul_px (-791898567/2500000000) (-145265823/500000000) hp7 hc7 (by norm_num)
  have hi7 : (-80777469/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-255366803/2500000000) := imul_px (-80777469/625000000) (-255366803/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (-773861339/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (-23719213/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-2496960827/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-3563634231/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp79 rp80 h1 h2
  have hx8r : (305677906626798447/10000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (352949851194094835891/11520000000000000000) := imul_nn (305677906626798447/10000000000000000) (352949851194094835891/11520000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5699059/1048576) (5772813/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (11203/2048) (36877/1048576) (by norm_num) hx8
  have hc8r : (264549897/400000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7128880437/10000000000) := cos_encl2 _ (11203/2048) (isub (264549897/400000000) (7128880437/10000000000) (imul_nn (1373837721/2000000000) (6873439257/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-12772059/500000000) (12772059/500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7329151/9765625) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1754274933/2500000000) := sin_encl2 _ (11203/2048) (iadd (-7329151/9765625) (-1754274933/2500000000) (imul_py (-7263321059/10000000000) (-7258829297/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-48345913/2000000000) (48345913/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (264549897/400000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7128880437/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7329151/9765625) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1754274933/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (240518057/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2213265161/10000000000) := imul_nn (240518057/1250000000) (2213265161/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-466010539/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-510373041/2500000000) := imul_px (-466010539/2000000000) (-510373041/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (188210889/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2118388309/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-7323974349/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1121025279/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp81 rp82 h1 h2
  have hx9r : (80748003217071687/2500000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (372941519185159861363/11520000000000000000) := imul_nn (80748003217071687/2500000000000000) (372941519185159861363/11520000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (926177/1048576) (1004063/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1885/2048) (38943/1048576) (by norm_num) hx9
  have hc9r : (2877595899/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3175254053/5000000000) := cos_encl2 _ (1885/2048) (isub (2877595899/5000000000) (3175254053/5000000000) (imul_nn (756345257/1250000000) (756867231/1250000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-147785129/5000000000) (147785129/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (772813779/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2045843577/2500000000) := sin_encl2 _ (1885/2048) (iadd (772813779/1000000000) (2045843577/2500000000) (imul_nn (7953011757/10000000000) (7958500341/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-224873967/10000000000) (224873967/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2877595899/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3175254053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (772813779/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2045843577/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (390317523/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (461304043/2500000000) := imul_nn (390317523/2500000000) (461304043/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (41929829/200000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1188888697/5000000000) := imul_nn (41929829/200000000) (1188888697/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (193769187/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3963604481/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5227482899/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3227349001/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp83 rp84 h1 h2
  have hx10r : (33848000866998717/1000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65137445931551635259/1920000000000000000) := imul_nn (33848000866998717/1000000000000000) (65137445931551635259/1920000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (2550211/1048576) (2632253/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (5061/2048) (41021/1048576) (by norm_num) hx10
  have hc10r : (-8078781261/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7586671413/10000000000) := cos_encl2 _ (5061/2048) (isub (-8078781261/10000000000) (-7586671413/10000000000) (imul_py (-7835724339/10000000000) (-1565945667/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-121528461/5000000000) (121528461/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2950855669/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6519543253/10000000000) := sin_encl2 _ (5061/2048) (iadd (2950855669/5000000000) (6519543253/10000000000) (imul_nn (6208250157/10000000000) (3106502217/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-306538819/10000000000) (306538819/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-8078781261/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7586671413/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2950855669/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6519543253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-2212310397/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1933307879/10000000000) := imul_px (-2212310397/10000000000) (-1933307879/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (751965151/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (111582837/625000000) := imul_nn (751965151/5000000000) (111582837/625000000) hp10 hs10 (by norm_num)
  have hS10 : (-274618527/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1015148301/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3723552597/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1442023609/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_nx (-222063691/2500000000) (60072803/5000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-27430978861/5000000000) (-5299436763/2500000000) hT hI10 (by norm_num)
  have e3 := icmul (-2212310397/1000000000) (-1933307879/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-9734164557/1250000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (-10102670059/2500000000) := iadd (-9734164557/1250000000) (-10102670059/2500000000) (iadd (-27875106243/5000000000) (-10538800723/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-404616549/1000000000) (1869619863/625000000) hT hS10 (by norm_num)
  have f2 := imul_nx (585822091/10000000000) (814527131/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (751965151/500000000) (111582837/62500000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (-2941059209/1250000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (14288792697/10000000000) := isub (-2941059209/1250000000) (14288792697/10000000000) (isub (-709402469/1250000000) (29328095717/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (31416253/400000000) (967885799/10000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (22107775439/10000000000) (2630456899/1000000000) hT hi10 (by norm_num)
  have hY := iadd (5723295441/2500000000) (27272454789/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-203722917/62500000) (-28419625821/10000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-781079859/10000000000) (-122194337/2000000000) hM hi10 (by norm_num)
  have hYI := isub (-6396939007/2000000000) (-13819272981/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-543359165691/2500000000) (-2768877/12800) hm hsq (by norm_num)
  have hwi := imul_nn (147/80) (27625813803/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (418210290631/10000000000) (240415826313/5000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (2763471929/10000000000) (2466053343/5000000000) hwi hi10 (by norm_num)
  have hZ := iadd (82221438/1953125) (30360234957/625000000) g1 g2 (by norm_num)
  have g3 := imul_px (-6111687511/10000000000) (-3552453227/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-194014583097/5000000000) (-81331992633/2500000000) hw hi10 (by norm_num)
  have hZI := isub (319216283021/10000000000) (384476712967/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-88001429163/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (-4780923979/1000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1409813/2000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (4185639103/1250000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4780923979/1000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_neg (d := (4780923979/1000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 10 σ t (9/16) (19/32) (169733/11520) (1148577/4194304) (4780923979/1000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (147/10) ≤ t) (h4 : t ≤ (169733/11520)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/10) ≤ t ∧ t ≤ (169733/11520) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp85 rp86 h1 h2
  have hx2r : (50946317771087529/5000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (58824975199066018661/5760000000000000000) := imul_nn (50946317771087529/5000000000000000) (58824975199066018661/5760000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4095819/1048576) (4120757/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1003/256) (12469/1048576) (by norm_num) hx2
  have hc2r : (-902237179/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-88134347/125000000) := cos_encl2 _ (1003/256) (isub (-902237179/1250000000) (-88134347/125000000) (imul_py (-1783643703/2500000000) (-356703519/500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4166131/500000000) (4166131/500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-3545912541/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6921650003/10000000000) := sin_encl2 _ (1003/256) (iadd (-3545912541/5000000000) (-6921650003/10000000000) (imul_py (-218968289/312500000) (-7006489837/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-42419917/5000000000) (42419917/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-902237179/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-88134347/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-3545912541/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6921650003/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4782712069/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4571843173/10000000000) := imul_px (-4782712069/10000000000) (-4571843173/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-4699174203/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-897626731/2000000000) := imul_px (-4699174203/10000000000) (-897626731/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (5217287931/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5428156827/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-4699174203/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-897626731/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp87 rp88 h1 h2
  have hx3r : (80748003217037583/5000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (186470759592655207267/11520000000000000000) := imul_nn (80748003217037583/5000000000000000) (186470759592655207267/11520000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (117401/32768) (118631/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (461/128) (615/32768) (by norm_num) hx3
  have hc3r : (-9043975327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4437882077/5000000000) := cos_encl2 _ (461/128) (isub (-9043975327/10000000000) (-4437882077/5000000000) (imul_py (-4480329419/5000000000) (-8959080643/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-83316489/10000000000) (83316489/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-575923413/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-266890787/625000000) := sin_encl2 _ (461/128) (iadd (-575923413/1250000000) (-266890787/625000000) (imul_py (-1109802719/2500000000) (-221921451/500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-42044107/2500000000) (42044107/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9043975327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4437882077/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-575923413/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-266890787/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1177629749/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4466885459/10000000000) := imul_px (-1177629749/2500000000) (-4466885459/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-479947913/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2149080223/10000000000) := imul_px (-479947913/2000000000) (-2149080223/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (101353787/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (120158921/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-887364221/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-3318606939/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp89 rp90 h1 h2
  have hx4r : (101892635542243413/5000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (11764995039805667587/576000000000000000) := imul_nn (101892635542243413/5000000000000000) (11764995039805667587/576000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1602963/1048576) (1652333/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3179/2048) (24685/1048576) (by norm_num) hx4
  have hc4r : (-49933711/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (210432847/5000000000) := cos_encl2 _ (3179/2048) (isub (-49933711/10000000000) (210432847/5000000000) (imul_nn (185440291/10000000000) (46372923/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-117687001/5000000000) (117687001/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4995571113/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5001323119/5000000000) := sin_encl2 _ (3179/2048) (iadd (4995571113/5000000000) (5001323119/5000000000) (imul_nn (999550897/1000000000) (4999139747/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-545843/1250000000) (545843/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-49933711/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (210432847/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4995571113/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5001323119/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-4384811/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (36957327/2000000000) := imul_px (-4384811/2000000000) (36957327/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (2100378207/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (219589689/500000000) := imul_nn (2100378207/5000000000) (219589689/500000000) hp4 hs4 (by norm_num)
  have hS4 : (6060561/125000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1146058003/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1449078677/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1122710049/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp91 rp92 h1 h2
  have hx5r : (236587373127675549/10000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (27317472519132815767/1152000000000000000) := imul_nn (236587373127675549/10000000000000000) (27317472519132815767/1152000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2521395/524288) (2549965/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (9905/2048) (14285/524288) (by norm_num) hx5
  have hc5r : (241589801/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (376890351/2500000000) := cos_encl2 _ (9905/2048) (isub (241589801/2500000000) (376890351/2500000000) (imul_nn (123673069/1000000000) (618594959/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-135185743/5000000000) (135185743/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9956882001/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977156107/2000000000) := sin_encl2 _ (9905/2048) (iadd (-9956882001/10000000000) (-1977156107/2000000000) (imul_py (-1240396617/1250000000) (-6199681/6250000) pt9.2 hd5.1 (by norm_num)) (imul_px (-6741813/2000000000) (6741813/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (241589801/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (376890351/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9956882001/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1977156107/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (70682543/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (57977799/1000000000) := imul_nn (70682543/2000000000) (57977799/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-3829217841/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-144615399/400000000) := imul_px (-3829217841/10000000000) (-144615399/400000000) hp5 hs5 (by norm_num)
  have hS5 : (167651519/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1725835993/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1345475039/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5860805073/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp93 rp94 h1 h2
  have hx6r : (263388641976386787/10000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (60824141998127304337/2304000000000000000) := imul_nn (263388641976386787/10000000000000000) (60824141998127304337/2304000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (39519/32768) (41505/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (633/512) (993/32768) (by norm_num) hx6
  have hc6r : (2994914971/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3568915497/10000000000) := cos_encl2 _ (633/512) (isub (2994914971/10000000000) (3568915497/10000000000) (imul_nn (328116159/1000000000) (1641334439/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-286246619/10000000000) (286246619/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1868407019/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9545328001/10000000000) := sin_encl2 _ (633/512) (iadd (1868407019/2000000000) (9545328001/10000000000) (imul_nn (4720756473/5000000000) (188917003/200000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-99477851/10000000000) (99477851/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2994914971/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3568915497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1868407019/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9545328001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (977326693/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1231712033/10000000000) := imul_nn (977326693/10000000000) (1231712033/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3048574119/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3294304773/10000000000) := imul_nn (3048574119/10000000000) (3294304773/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (56737009/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1478774013/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-919700269/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-25665003/100000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp95 rp96 h1 h2
  have hx7r : (286048791910993713/10000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27523763944146389461/960000000000000000) := imul_nn (286048791910993713/10000000000000000) (27523763944146389461/960000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3640565/1048576) (3709707/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3589/1024) (34571/1048576) (by norm_num) hx7
  have hc7r : (-9464484767/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9225089463/10000000000) := cos_encl2 _ (3589/1024) (isub (-9464484767/10000000000) (-9225089463/10000000000) (imul_py (-467366361/500000000) (-934224701/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-117157547/10000000000) (117157547/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-3861692173/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-40542599/125000000) := sin_encl2 _ (3589/1024) (iadd (-3861692173/10000000000) (-40542599/125000000) (imul_py (-3553515703/10000000000) (-355158439/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-30817647/1000000000) (30817647/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-9464484767/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9225089463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-3861692173/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-40542599/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-372589197/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2733909169/10000000000) := imul_px (-372589197/1250000000) (-2733909169/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-60809429/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-96120289/1000000000) := imul_px (-60809429/500000000) (-96120289/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (-145641161/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (223638857/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-611873707/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-352770319/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp97 rp98 h1 h2
  have hx8r : (305677906626798447/10000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (352949851194094835891/11520000000000000000) := imul_nn (305677906626798447/10000000000000000) (352949851194094835891/11520000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5699059/1048576) (5772813/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (11203/2048) (36877/1048576) (by norm_num) hx8
  have hc8r : (264549897/400000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7128880437/10000000000) := cos_encl2 _ (11203/2048) (isub (264549897/400000000) (7128880437/10000000000) (imul_nn (1373837721/2000000000) (6873439257/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-12772059/500000000) (12772059/500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7329151/9765625) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1754274933/2500000000) := sin_encl2 _ (11203/2048) (iadd (-7329151/9765625) (-1754274933/2500000000) (imul_py (-7263321059/10000000000) (-7258829297/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-48345913/2000000000) (48345913/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (264549897/400000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7128880437/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7329151/9765625) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1754274933/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (450771129/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2074014767/10000000000) := imul_nn (450771129/2500000000) (2074014767/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1091727233/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1913049147/10000000000) := imul_px (-1091727233/5000000000) (-1913049147/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (159488807/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (287206703/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-3539222061/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-5440752337/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp99 rp100 h1 h2
  have hx9r : (80748003217071687/2500000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (372941519185159861363/11520000000000000000) := imul_nn (80748003217071687/2500000000000000) (372941519185159861363/11520000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (926177/1048576) (1004063/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1885/2048) (38943/1048576) (by norm_num) hx9
  have hc9r : (2877595899/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3175254053/5000000000) := cos_encl2 _ (1885/2048) (isub (2877595899/5000000000) (3175254053/5000000000) (imul_nn (756345257/1250000000) (756867231/1250000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-147785129/5000000000) (147785129/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (772813779/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2045843577/2500000000) := sin_encl2 _ (1885/2048) (iadd (772813779/1000000000) (2045843577/2500000000) (imul_nn (7953011757/10000000000) (7958500341/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-224873967/10000000000) (224873967/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2877595899/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3175254053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (772813779/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2045843577/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1457665967/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (344553913/2000000000) := imul_nn (1457665967/10000000000) (344553913/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (1957370639/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (277498823/1250000000) := imul_nn (1957370639/10000000000) (277498823/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (419124239/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4020423189/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5121073483/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3220761753/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp101 rp102 h1 h2
  have hx10r : (33848000866998717/1000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65137445931551635259/1920000000000000000) := imul_nn (33848000866998717/1000000000000000) (65137445931551635259/1920000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (2550211/1048576) (2632253/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (5061/2048) (41021/1048576) (by norm_num) hx10
  have hc10r : (-8078781261/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7586671413/10000000000) := cos_encl2 _ (5061/2048) (isub (-8078781261/10000000000) (-7586671413/10000000000) (imul_py (-7835724339/10000000000) (-1565945667/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-121528461/5000000000) (121528461/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2950855669/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6519543253/10000000000) := sin_encl2 _ (5061/2048) (iadd (2950855669/5000000000) (6519543253/10000000000) (imul_nn (6208250157/10000000000) (3106502217/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-306538819/10000000000) (306538819/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-8078781261/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7586671413/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2950855669/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6519543253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-2058714407/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-449770501/2500000000) := imul_px (-2058714407/10000000000) (-449770501/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (349878823/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (83068703/500000000) := imul_nn (349878823/2500000000) (83068703/500000000) hp10 hs10 (by norm_num)
  have hS10 : (9226697/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (444268237/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3721558191/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1559387693/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-902419857/10000000000) (-2768009/2000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-856758947/156250000) (-22922999087/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (-2058714407/1000000000) (-449770501/250000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-15264427307/2000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (-10231914793/2500000000) := iadd (-15264427307/2000000000) (-10231914793/2500000000) (iadd (-11146998493/2000000000) (-5734209783/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (542529783/10000000000) (130914897/40000000) hT hS10 (by norm_num)
  have f2 := imul_nx (36548149/625000000) (188985377/1250000000) hM hI10 (by norm_num)
  have f3 := icmul (349878823/250000000) (83068703/50000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (-17583093833/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (9074400473/5000000000) := isub (-17583093833/10000000000) (9074400473/5000000000) (isub (-969353233/10000000000) (16071976933/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (674655751/10000000000) (104544091/1250000000) hM hr10 (by norm_num)
  have u2 := imul_nn (2571609349/1250000000) (244782989/100000000) hT hi10 (by norm_num)
  have hY := iadd (21247530543/10000000000) (6328662907/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-236973587/78125000) (-13223252729/5000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-168733303/2500000000) (-262409117/5000000000) hM hi10 (by norm_num)
  have hYI := isub (-14903900451/5000000000) (-12885786123/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1086689034507/5000000000) (-1384401/6400) hm hsq (by norm_num)
  have hwi := imul_nn (441/160) (36834418403/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (48645525887/1250000000) (223718237127/5000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (3857414023/10000000000) (244782989/400000000) hwi hi10 (by norm_num)
  have hZ := iadd (393021621119/10000000000) (453556048979/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-236973587/312500000) (-4958719773/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-90269848661/2500000000) (-12109314811/400000000) hw hi10 (by norm_num)
  have hZI := isub (295149715491/10000000000) (356120674871/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-42852141087/5000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (-47771790701/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-559431687/2500000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (4502546711/1250000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (47771790701/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_neg (d := (47771790701/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 10 σ t (19/32) (5/8) (169733/11520) (4275335/16777216) (47771790701/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (169733/11520) ≤ t) (h4 : t ≤ (85061/5760)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (169733/11520) ≤ t ∧ t ≤ (85061/5760) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp103 rp104 h1 h2
  have hx2r : (6536108355434617959/640000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (29479896162842550437/2880000000000000000) := imul_nn (6536108355434617959/640000000000000000) (29479896162842550437/2880000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4120361/1048576) (4145367/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1009/256) (12503/1048576) (by norm_num) hx2
  have hc2r : (-7053924697/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6882388229/10000000000) := cos_encl2 _ (1009/256) (isub (-7053924697/10000000000) (-6882388229/10000000000) (imul_py (-139368083/200000000) (-870988597/1250000000) pt56.1 hd2.1 (by norm_num)) (imul_nx (-85520547/10000000000) (85520547/10000000000) pt56.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7255351887/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1417732489/2000000000) := sin_encl2 _ (1009/256) (iadd (-7255351887/10000000000) (-1417732489/2000000000) (imul_py (-7172262099/10000000000) (-7171752233/10000000000) pt56.2 hd2.1 (by norm_num)) (imul_nx (-20772447/2500000000) (20772447/2500000000) pt56.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7053924697/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6882388229/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7255351887/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1417732489/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4776409201/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-89253511/200000000) := imul_px (-4776409201/10000000000) (-89253511/200000000) hp2 hc2 (by norm_num)
  have hi2 : (-4912801171/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4596427799/10000000000) := imul_px (-4912801171/10000000000) (-4596427799/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (5223590799/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (110746489/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-4912801171/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4596427799/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp105 rp106 h1 h2
  have hx3r : (93235379796173061737/5760000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (93449059886473723939/5760000000000000000) := imul_nn (93235379796173061737/5760000000000000000) (93449059886473723939/5760000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (3795757/1048576) (3835091/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1863/512) (19667/1048576) (by norm_num) hx3
  have hc3r : (-4439615311/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8698805571/10000000000) := cos_encl2 _ (1863/512) (isub (-4439615311/5000000000) (-8698805571/10000000000) (imul_py (-70318329/80000000) (-2197061267/2500000000) pt57.1 hd3.1 (by norm_num)) (imul_nx (-89439497/10000000000) (89439497/10000000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2466731643/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4602903413/10000000000) := sin_encl2 _ (1863/512) (iadd (-2466731643/5000000000) (-4602903413/10000000000) (imul_py (-476860273/1000000000) (-4767763969/10000000000) pt57.2 hd3.1 (by norm_num)) (imul_nx (-41215139/2500000000) (41215139/2500000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4439615311/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8698805571/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2466731643/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4602903413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1196560817/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4377827919/10000000000) := imul_px (-1196560817/2500000000) (-4377827919/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-265932449/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2316492639/10000000000) := imul_px (-265932449/1000000000) (-2316492639/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (437347531/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1159496531/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-7572125661/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-3456460219/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp107 rp108 h1 h2
  have hx4r : (39216650132634016369/1920000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (5895979232564733379/288000000000000000) := imul_nn (39216650132634016369/1920000000000000000) (5895979232564733379/288000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (826091/524288) (850709/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (3275/2048) (12309/524288) (by norm_num) hx4
  have hc4r : (-16184099/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-48450373/10000000000) := cos_encl2 _ (3275/2048) (isub (-16184099/312500000) (-48450373/10000000000) (imul_py (-283209797/10000000000) (-8847867/312500000) pt58.1 hd4.1 (by norm_num)) (imul_px (-234681371/10000000000) (234681371/10000000000) pt58.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9986584859/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10002637881/10000000000) := sin_encl2 _ (3275/2048) (iadd (9986584859/10000000000) (10002637881/10000000000) (imul_nn (9993233933/10000000000) (9995988807/10000000000) pt58.2 hd4.1 (by norm_num)) (imul_nx (-3324537/5000000000) (3324537/5000000000) pt58.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-16184099/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-48450373/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9986584859/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10002637881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-237454227/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-4074173/2000000000) := imul_px (-237454227/10000000000) (-4074173/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4198840277/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4586231209/10000000000) := imul_nn (4198840277/10000000000) (4586231209/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (24986663/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (569562833/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-421660673/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2326689229/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp109 rp110 h1 h2
  have hx5r : (91058241730339578137/3840000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (13690039826963268439/576000000000000000) := imul_nn (91058241730339578137/3840000000000000000) (13690039826963268439/576000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2549807/524288) (2578385/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (313/64) (14289/524288) (by norm_num) hx5
  have hc5r : (188007031/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2041161591/10000000000) := cos_encl2 _ (313/64) (isub (188007031/1250000000) (2041161591/10000000000) (imul_nn (177227969/1000000000) (1772938149/10000000000) pt59.1 hd5.1 (by norm_num)) (imul_nx (-134111721/5000000000) (134111721/5000000000) pt59.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9889899509/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9789604729/10000000000) := sin_encl2 _ (313/64) (iadd (-9889899509/10000000000) (-9789604729/10000000000) (imul_py (-9841579667/10000000000) (-9837924571/10000000000) pt59.2 hd5.1 (by norm_num)) (imul_px (-24159921/5000000000) (24159921/5000000000) pt59.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (188007031/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2041161591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9889899509/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9789604729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (550056957/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (825480647/10000000000) := imul_nn (550056957/10000000000) (825480647/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-799928891/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1790105987/5000000000) := imul_px (-799928891/2000000000) (-1790105987/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (749950261/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1964606313/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7372929839/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5906901203/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp111 rp112 h1 h2
  have hx6r : (304120709990326928693/11520000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (30481770442416658129/1152000000000000000) := imul_nn (304120709990326928693/11520000000000000000) (30481770442416658129/1152000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (664071/524288) (695801/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (83/64) (15865/524288) (by norm_num) hx6
  have hc6r : (1206264361/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2996405529/10000000000) := cos_encl2 _ (83/64) (isub (1206264361/5000000000) (2996405529/10000000000) (imul_nn (2703847881/10000000000) (270508637/1000000000) pt60.1 hd6.1 (by norm_num)) (imul_px (-291319159/10000000000) (291319159/10000000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9540911661/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2427257907/2500000000) := sin_encl2 _ (83/64) (iadd (9540911661/10000000000) (2427257907/2500000000) (imul_nn (150355747/156250000) (9627175481/10000000000) pt60.2 hd6.1 (by norm_num)) (imul_px (-81856147/10000000000) (81856147/10000000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1206264361/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2996405529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9540911661/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2427257907/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (787277349/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (546840541/5000000000) := imul_nn (787277349/10000000000) (546840541/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3113473249/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (885943517/2500000000) := imul_nn (3113473249/10000000000) (885943517/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (153722761/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (611657479/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-425945659/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-472625427/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp113 rp114 h1 h2
  have hx7r : (330285167329446910807/11520000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13793421932405814037/480000000000000000) := imul_nn (330285167329446910807/11520000000000000000) (13793421932405814037/480000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3709697/1048576) (3778815/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (7313/2048) (34559/1048576) (by norm_num) hx7
  have hc7r : (-923011087/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-559428879/625000000) := cos_encl2 _ (7313/2048) (isub (-923011087/1000000000) (-559428879/625000000) (imul_py (-2273238933/2500000000) (-4544008601/5000000000) pt61.1 hd7.1 (by norm_num)) (imul_nx (-68577569/5000000000) (68577569/5000000000) pt61.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-892238957/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-964890693/2500000000) := sin_encl2 _ (7313/2048) (iadd (-892238957/2000000000) (-964890693/2500000000) (imul_py (-416150887/1000000000) (-4159248687/10000000000) pt61.2 hd7.1 (by norm_num)) (imul_nx (-59937183/2000000000) (59937183/2000000000) pt61.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-923011087/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-559428879/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-892238957/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-964890693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-96536047/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2652640277/10000000000) := imul_px (-96536047/312500000) (-2652640277/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1493082337/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1143803981/10000000000) := imul_px (-1493082337/10000000000) (-1143803981/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (-775962947/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (202823559/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5752538927/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-876732779/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp115 rp116 h1 h2
  have hx8r : (352949851193784903433/11520000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (176879376976904319347/5760000000000000000) := imul_nn (352949851193784903433/11520000000000000000) (176879376976904319347/5760000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5772687/1048576) (5846641/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (11347/2048) (36977/1048576) (by norm_num) hx8
  have hc8r : (7123684419/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3802604759/5000000000) := cos_encl2 _ (11347/2048) (isub (7123684419/10000000000) (3802604759/5000000000) (imul_nn (368107837/500000000) (7366737197/10000000000) pt62.1 hd8.1 (by norm_num)) (imul_nx (-238472321/10000000000) (238472321/10000000000) pt62.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-877783029/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6498498019/10000000000) := sin_encl2 _ (11347/2048) (iadd (-877783029/1250000000) (-6498498019/10000000000) (imul_py (-6762483499/10000000000) (-211196211/312500000) pt62.2 hd8.1 (by norm_num)) (imul_px (-259780733/10000000000) (259780733/10000000000) pt62.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (7123684419/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (3802604759/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-877783029/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6498498019/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (388421397/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (295143561/1250000000) := imul_nn (388421397/2000000000) (295143561/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-2180164601/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-442916111/2500000000) := imul_px (-2180164601/10000000000) (-442916111/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (390181091/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1383397803/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-991587941/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-131964889/250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp117 rp118 h1 h2
  have hx9r : (93235379796212439793/2880000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (186898119772871998771/5760000000000000000) := imul_nn (93235379796212439793/2880000000000000000) (186898119772871998771/5760000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (1003975/1048576) (1081913/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2037/2048) (38969/1048576) (by norm_num) hx9
  have hc9r : (513273973/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5759780143/10000000000) := cos_encl2 _ (2037/2048) (isub (513273973/1000000000) (5759780143/10000000000) (imul_nn (544437877/1000000000) (5448141103/10000000000) pt63.1 hd9.1 (by norm_num)) (imul_px (-60867/1953125) (60867/1953125) pt63.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (4088652181/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8588041739/10000000000) := sin_encl2 _ (2037/2048) (iadd (4088652181/5000000000) (8588041739/10000000000) (imul_nn (261868051/312500000) (8385568469/10000000000) pt63.2 hd9.1 (by norm_num)) (imul_px (-20247327/1000000000) (20247327/1000000000) pt63.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (513273973/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5759780143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (4088652181/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (8588041739/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (650006141/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1673573089/10000000000) := imul_nn (650006141/5000000000) (1673573089/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (414226969/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2495358361/10000000000) := imul_nn (414226969/2000000000) (2495358361/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1690193373/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (888073739/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5861568683/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2783237199/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp119 rp120 h1 h2
  have hx10r : (39082467558899953963/1152000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32643365099207070203/960000000000000000) := imul_nn (39082467558899953963/1152000000000000000) (32643365099207070203/960000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (657935/262144) (678385/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1305/512) (10225/262144) (by norm_num) hx10
  have hc10r : (-1702379931/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8069779651/10000000000) := cos_encl2 _ (1305/512) (isub (-1702379931/2000000000) (-8069779651/10000000000) (imul_py (-8293994299/10000000000) (-8287685007/10000000000) pt64.1 hd10.1 (by norm_num)) (imul_px (-54476339/2500000000) (54476339/2500000000) pt64.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1051760247/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (59100701/100000000) := sin_encl2 _ (1305/512) (iadd (1051760247/2000000000) (59100701/100000000) (imul_nn (2791155401/5000000000) (5586560533/10000000000) pt64.2 hd10.1 (by norm_num)) (imul_nx (-323509567/10000000000) (323509567/10000000000) pt64.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-1702379931/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8069779651/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1051760247/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (59100701/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1165458223/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-956822469/5000000000) := imul_px (-1165458223/5000000000) (-956822469/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (77941087/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (809212993/5000000000) := imul_nn (77941087/625000000) (809212993/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (-640723073/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2526723757/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-4614511291/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1164811213/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp121 rp122 h1 h2
  have hx11r : (203500979168863432561/5760000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (22663041088842012227/640000000000000000) := imul_nn (203500979168863432561/5760000000000000000) (22663041088842012227/640000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (4104229/1048576) (4189147/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (8099/2048) (42459/1048576) (by norm_num) hx11
  have hc11r : (-895919923/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6573496163/10000000000) := cos_encl2 _ (8099/2048) (isub (-895919923/1250000000) (-6573496163/10000000000) (imul_py (-6873245129/10000000000) (-3433805209/5000000000) pt65.1 hd11.1 (by norm_num)) (imul_nx (-58822851/2000000000) (58822851/2000000000) pt65.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-7541816601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3489619137/5000000000) := sin_encl2 _ (8099/2048) (iadd (-7541816601/10000000000) (-3489619137/5000000000) (imul_py (-7263504761/10000000000) (-3628775057/5000000000) pt65.2 hd11.1 (by norm_num)) (imul_nx (-1739449/62500000) (1739449/62500000) pt65.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-895919923/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-6573496163/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-7541816601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3489619137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1860270437/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-734337481/5000000000) := imul_px (-1860270437/10000000000) (-734337481/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (-1957459883/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-1559327373/10000000000) := imul_px (-1957459883/10000000000) (-1559327373/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-250099351/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (211609759/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-3285985587/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1362069293/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp123 rp124 h1 h2
  have hx12r : (421770660388307564179/11520000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (211368644537693027473/5760000000000000000) := imul_nn (421770660388307564179/11520000000000000000) (211368644537693027473/5760000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (85133/16384) (86515/16384) hx12r (by norm_num)
  have hd12 := dtrig _ (1341/256) (691/16384) (by norm_num) hx12
  have hc12r : (4650620383/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2692306611/5000000000) := cos_encl2 _ (1341/256) (isub (4650620383/10000000000) (2692306611/5000000000) (imul_nn (5015384531/10000000000) (2509924537/5000000000) pt66.1 hd12.1 (by norm_num)) (imul_nx (-91191037/2500000000) (91191037/2500000000) pt66.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-8860477407/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-263417443/312500000) := sin_encl2 _ (1341/256) (iadd (-8860477407/10000000000) (-263417443/312500000) (imul_py (-8648763801/10000000000) (-4320535891/5000000000) pt66.2 hd12.1 (by norm_num)) (imul_px (-105856803/5000000000) (105856803/5000000000) pt66.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (4650620383/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (2692306611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-8860477407/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-263417443/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (984061597/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (1330807821/10000000000) := imul_nn (984061597/10000000000) (1330807821/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-2189868083/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-445908663/2500000000) := imul_px (-2189868083/10000000000) (-445908663/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-1516931913/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (298607077/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-8761839257/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-2253886619/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp126 rp127 h1 h2
  have hx13r : (145118849763286616689/3840000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (21817715729511175823/576000000000000000) := imul_nn (145118849763286616689/3840000000000000000) (21817715729511175823/576000000000000000) hT hL13 (by norm_num)
  have hx13 := ared 6 (24183/262144) (46985/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (139/1024) (11401/262144) (by norm_num) hx13
  have hc13r : (4919893089/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9966866667/10000000000) := cos_encl2 _ (139/1024) (isub (4919893089/5000000000) (9966866667/10000000000) (imul_nn (4949320587/5000000000) (9908011671/10000000000) pt125.1 hd13.1 (by norm_num)) (imul_px (-14713749/2500000000) (14713749/2500000000) pt125.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (921064303/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1784170023/10000000000) := sin_encl2 _ (139/1024) (iadd (921064303/10000000000) (1784170023/10000000000) (imul_nn (1351977241/10000000000) (270651417/2000000000) pt125.2 hd13.1 (by norm_num)) (imul_px (-215456469/5000000000) (215456469/5000000000) pt125.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (4919893089/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (9966866667/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (921064303/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1784170023/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (990240587/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (2354863969/10000000000) := imul_nn (990240587/5000000000) (2354863969/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (92692589/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (52693061/1250000000) := imul_nn (92692589/5000000000) (52693061/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (463549261/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (948744117/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-8576454079/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-3268983/8000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-518844439/2500000000) (-43457743/2500000000) hM hS13 (by norm_num)
  have e2 := imul_px (-63326541703/5000000000) (-30102771893/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (12873127631/5000000000) (30613231597/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-1029822059/100000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (-29766143161/10000000000) := iadd (-1029822059/100000000) (-29766143161/10000000000) (iadd (-64364230581/5000000000) (-30189687379/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6829826971/10000000000) (17513264613/2500000000) hT hS13 (by norm_num)
  have f2 := imul_nx (1532335781/10000000000) (187609933/500000000) hM hI13 (by norm_num)
  have f3 := icmul (1205003657/5000000000) (685009793/1250000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-2402450033/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (66110715357/10000000000) := isub (-2402450033/10000000000) (66110715357/10000000000) (isub (3077628311/10000000000) (68520722671/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1030252987/10000000000) (-18567011/250000000) hM hr13 (by norm_num)
  have u2 := imul_nn (682855521/2500000000) (48634163/78125000) hT hi13 (by norm_num)
  have hY := iadd (1701169097/10000000000) (685311553/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (364749361/125000000) (34775535429/10000000000) hT hr13 (by norm_num)
  have v2 := imul_py (-92212857/5000000000) (-69519441/10000000000) hM hi13 (by norm_num)
  have hYI := isub (29249468321/10000000000) (34959961143/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2183535192721/10000000000) (-2172948381513/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (18417209201/10000000000) (18459418403/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-514192835039/10000000000) (-215174168083/5000000000) hw hr13 (by norm_num)
  have g2 := imul_nn (4267847/125000000) (48634163/312500000) hwi hi13 (by norm_num)
  have hZ := iadd (-513851407279/10000000000) (-8575840859/200000000) g1 g2 (by norm_num)
  have g3 := imul_nn (364749361/1000000000) (4346941929/5000000000) hwi hr13 (by norm_num)
  have g4 := imul_py (-18409144497/2000000000) (-40283242249/10000000000) hw hi13 (by norm_num)
  have hZI := isub (43930735859/10000000000) (100739606343/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-10901737139/1000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (-667307893/200000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-4900205831/2500000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (10426349581/2000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (667307893/200000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_neg (d := (667307893/200000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 13 σ t (9/16) (5/8) (85061/5760) (990985/4194304) (667307893/200000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (85061/5760) ≤ t) (h4 : t ≤ (56837/3840)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (85061/5760) ≤ t ∧ t ≤ (56837/3840) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (3275544018085016103/320000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19698203150768061029/1920000000000000000) := imul_nn (3275544018085016103/320000000000000000) (19698203150768061029/1920000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2072203/524288) (2084725/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (8119/2048) (6261/524288) (by norm_num) hx2
  have hc2r : (-861190423/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-671396331/1000000000) := cos_encl2 _ (8119/2048) (isub (-861190423/1250000000) (-671396331/1000000000) (imul_py (-3400992927/5000000000) (-170037521/250000000) pt128.1 hd2.1 (by norm_num)) (imul_nx (-8753753/1000000000) (8753753/1000000000) pt128.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-3705753791/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3624263747/5000000000) := sin_encl2 _ (8119/2048) (iadd (-3705753791/5000000000) (-3624263747/5000000000) (imul_py (-45814243/62500000) (-1832439049/2500000000) pt128.2 hd2.1 (by norm_num)) (imul_nx (-40614351/5000000000) (40614351/5000000000) pt128.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-861190423/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-671396331/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-3705753791/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3624263747/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4871629853/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2322879541/5000000000) := imul_px (-4871629853/10000000000) (-2322879541/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-2620364253/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-5015653331/10000000000) := imul_px (-2620364253/5000000000) (-5015653331/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (5128370147/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2677120459/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-2620364253/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-5015653331/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (46724529943159413929/2880000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62441826651079896163/3840000000000000000) := imul_nn (46724529943159413929/2880000000000000000) (62441826651079896163/3840000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1917341/524288) (1936995/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (941/256) (9827/524288) (by norm_num) hx3
  have hc3r : (-1740450319/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-850987719/1000000000) := cos_encl2 _ (941/256) (isub (-1740450319/2000000000) (-850987719/1000000000) (imul_py (-8606820329/10000000000) (-1075663557/1250000000) pt129.1 hd3.1 (by norm_num)) (imul_nx (-47715633/5000000000) (47715633/5000000000) pt129.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2626375267/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-123230301/250000000) := sin_encl2 _ (941/256) (iadd (-2626375267/5000000000) (-123230301/250000000) (imul_py (-5091428467/10000000000) (-5090534107/10000000000) pt129.2 hd3.1 (by norm_num)) (imul_nx (-161322067/10000000000) (161322067/10000000000) pt129.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1740450319/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-850987719/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2626375267/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-123230301/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5024248767/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4747363853/10000000000) := imul_px (-5024248767/10000000000) (-4747363853/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-151633891/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1374917789/5000000000) := imul_px (-151633891/500000000) (-1374917789/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (5206069/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (121375413/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-4136703163/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-7765488909/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19653264108523281073/960000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3939640630151088643/192000000000000000) := imul_nn (19653264108523281073/960000000000000000) (3939640630151088643/192000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1701401/1048576) (1750503/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3371/2048) (24551/1048576) (by norm_num) hx4
  have hc4r : (-61547749/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-51760831/1000000000) := cos_encl2 _ (3371/2048) (isub (-61547749/625000000) (-51760831/1000000000) (imul_py (-93911139/1250000000) (-375541591/5000000000) pt130.1 hd4.1 (by norm_num)) (imul_px (-29184359/1250000000) (29184359/1250000000) pt130.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9951414619/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (399573149/400000000) := sin_encl2 _ (3371/2048) (iadd (9951414619/10000000000) (399573149/400000000) (imul_nn (4984502523/5000000000) (4985869149/5000000000) pt130.2 hd4.1 (by norm_num)) (imul_nx (-17590427/10000000000) (17590427/10000000000) pt130.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-61547749/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-51760831/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9951414619/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (399573149/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-49238211/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-247831629/10000000000) := imul_px (-49238211/1000000000) (-247831629/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (595594017/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2497332777/5000000000) := imul_nn (595594017/1250000000) (2497332777/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (-38826073/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (89761359/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-350865419/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-554164671/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45633466089825872729/1920000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9147562262906752663/384000000000000000) := imul_nn (45633466089825872729/1920000000000000000) (9147562262906752663/384000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1289073/262144) (1303439/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (10127/2048) (7183/262144) (by norm_num) hx5
  have hc5r : (2035973681/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (642530169/2500000000) := cos_encl2 _ (10127/2048) (isub (2035973681/10000000000) (642530169/2500000000) (imul_nn (2302614807/10000000000) (46069591/200000000) pt131.1 hd5.1 (by norm_num)) (imul_nx (-133320563/5000000000) (133320563/5000000000) pt131.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1958840173/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9664312599/10000000000) := sin_encl2 _ (10127/2048) (iadd (-1958840173/2000000000) (-9664312599/10000000000) (imul_py (-9731083289/10000000000) (-389097207/400000000) pt131.2 hd5.1 (by norm_num)) (imul_px (-7889697/1250000000) (7889697/1250000000) pt131.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (2035973681/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (642530169/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1958840173/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9664312599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (865853011/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (229878671/2000000000) := imul_nn (865853011/10000000000) (229878671/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-4380101483/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-411001097/1000000000) := imul_px (-4380101483/10000000000) (-411001097/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (477592281/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1508438791/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7888755673/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-275233373/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (152408852211928139381/5760000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20367646590513109393/768000000000000000) := imul_nn (152408852211928139381/5760000000000000000) (20367646590513109393/768000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (173949/131072) (181891/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (695/512) (3971/131072) (by norm_num) hx6
  have hc6r : (910262893/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2413682879/10000000000) := cos_encl2 _ (695/512) (isub (910262893/5000000000) (2413682879/10000000000) (imul_nn (423323683/2000000000) (8470361/40000000) pt132.1 hd6.1 (by norm_num)) (imul_px (-296092629/10000000000) (296092629/10000000000) pt132.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9704578633/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4918687151/5000000000) := sin_encl2 _ (695/512) (iadd (9704578633/10000000000) (4918687151/5000000000) (imul_nn (9768733837/10000000000) (4886609549/5000000000) pt132.2 hd6.1 (by norm_num)) (imul_px (-16038801/2500000000) (16038801/2500000000) pt132.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (910262893/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2413682879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9704578633/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4918687151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (140550963/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (985382233/10000000000) := imul_nn (140550963/2000000000) (985382233/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (749227439/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4016092561/10000000000) := imul_nn (749227439/2000000000) (4016092561/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (147543387/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (77931907/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2071309239/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-716185441/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (165521063188714532119/5760000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (9216641261825622229/320000000000000000) := imul_nn (165521063188714532119/5760000000000000000) (9216641261825622229/320000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3778221/1048576) (3847507/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (7447/2048) (34643/1048576) (by norm_num) hx7
  have hc7r : (-8958243327/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-34559069/40000000) := cos_encl2 _ (7447/2048) (isub (-8958243327/10000000000) (-34559069/40000000) (imul_py (-4400703507/5000000000) (-8796603563/10000000000) pt133.1 hd7.1 (by norm_num)) (imul_nx (-156836313/10000000000) (156836313/10000000000) pt133.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-6297389/12500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-890751237/2000000000) := sin_encl2 _ (7447/2048) (iadd (-6297389/12500000) (-890751237/2000000000) (imul_py (-18543473/39062500) (-4744538297/10000000000) pt133.2 hd7.1 (by norm_num)) (imul_nx (-9086941/312500000) (9086941/312500000) pt133.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-8958243327/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-34559069/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-6297389/12500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-890751237/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1692949499/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-3072865121/10000000000) := imul_px (-1692949499/5000000000) (-3072865121/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-476038043/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-79202319/500000000) := imul_px (-476038043/2500000000) (-79202319/500000000) hp7 hs7 (by norm_num)
  have hS7 : (-1102775951/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (-579044097/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-120935413/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-278049259/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (176879376976748997961/5760000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118189218904507480499/3840000000000000000) := imul_nn (176879376976748997961/5760000000000000000) (118189218904507480499/3840000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5845807/1048576) (5919953/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5745/1024) (37073/1048576) (by norm_num) hx8
  have hc8r : (3797681291/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2010231399/2500000000) := cos_encl2 _ (5745/1024) (isub (3797681291/5000000000) (2010231399/2500000000) (imul_nn (7815700123/10000000000) (1564117611/2000000000) pt134.1 hd8.1 (by norm_num)) (imul_nx (-220337541/10000000000) (220337541/10000000000) pt134.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3254273873/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5951649999/10000000000) := sin_encl2 _ (5745/1024) (iadd (-3254273873/5000000000) (-5951649999/10000000000) (imul_py (-6232046413/10000000000) (-1557037833/2500000000) pt134.2 hd8.1 (by norm_num)) (imul_px (-276501333/10000000000) (276501333/10000000000) pt134.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (3797681291/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2010231399/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3254273873/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5951649999/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2516412137/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1421448829/5000000000) := imul_nn (2516412137/10000000000) (1421448829/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1150560027/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1971835331/10000000000) := imul_px (-1150560027/5000000000) (-1971835331/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (62172047/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2263853561/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-521743169/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-256824939/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (46724529943179148081/1440000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124883653302109377907/3840000000000000000) := imul_nn (46724529943179148081/1440000000000000000) (124883653302109377907/3840000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (540887/524288) (579881/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (2189/2048) (19497/524288) (by norm_num) hx9
  have hc9r : (280126061/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (513735111/1000000000) := cos_encl2 _ (2189/2048) (isub (280126061/625000000) (513735111/1000000000) (imul_nn (240401031/500000000) (2405673733/5000000000) pt135.1 hd9.1 (by norm_num)) (imul_px (-81500911/2500000000) (81500911/2500000000) pt135.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (536342659/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (894538889/1000000000) := sin_encl2 _ (2189/2048) (iadd (536342659/625000000) (894538889/1000000000) (imul_nn (1752080979/2000000000) (8766466539/10000000000) pt135.2 hd9.1 (by norm_num)) (imul_px (-178922351/10000000000) (178922351/10000000000) pt135.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (280126061/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (513735111/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (536342659/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (894538889/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (8717901/62500000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1712451187/10000000000) := imul_nn (8717901/62500000) (1712451187/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (66766829/250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2981797719/10000000000) := imul_nn (66766829/250000000) (2981797719/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (341144879/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (994076187/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-709652193/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-859706439/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (19586019059508692971/576000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (21812004821758881851/640000000000000000) := imul_nn (19586019059508692971/576000000000000000) (21812004821758881851/640000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (2713269/1048576) (2794827/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (5379/2048) (40779/1048576) (by norm_num) hx10
  have hc10r : (-8893887137/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8504127371/10000000000) := cos_encl2 _ (5379/2048) (isub (-8893887137/10000000000) (-8504127371/10000000000) (imul_py (-2175574411/2500000000) (-8491911/9765625) pt136.1 hd10.1 (by norm_num)) (imul_px (-191589493/10000000000) (191589493/10000000000) pt136.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4584303967/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (42119137/80000000) := sin_encl2 _ (5379/2048) (iadd (4584303967/10000000000) (42119137/80000000) (imul_nn (2461367661/5000000000) (492646077/1000000000) pt136.2 hd10.1 (by norm_num)) (imul_nx (-67686271/2000000000) (67686271/2000000000) pt136.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-8893887137/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8504127371/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4584303967/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (42119137/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-2812495367/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1251265589/5000000000) := imul_px (-2812495367/10000000000) (-1251265589/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1349034781/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1664905849/10000000000) := imul_nn (1349034781/10000000000) (1664905849/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-276692743/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (147377357/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-4328182763/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1773919907/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (101983684899711266737/2880000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (45429724540030570377/1280000000000000000) := imul_nn (101983684899711266737/2880000000000000000) (45429724540030570377/1280000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (261821/65536) (267139/65536) hx11r (by norm_num)
  have hd11 := dtrig _ (8265/2048) (2659/65536) (by norm_num) hx11
  have hc11r : (-102795267/156250000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5941113623/10000000000) := cos_encl2 _ (8265/2048) (isub (-102795267/156250000) (-5941113623/10000000000) (imul_py (-195705709/312500000) (-6257428023/10000000000) pt137.1 hd11.1 (by norm_num)) (imul_nx (-395393/12500000) (395393/12500000) pt137.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-8050249143/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-753564717/1000000000) := sin_encl2 _ (8265/2048) (iadd (-8050249143/10000000000) (-753564717/1000000000) (imul_py (-7796156623/10000000000) (-778973969/1000000000) pt137.2 hd11.1 (by norm_num)) (imul_nx (-6352313/250000000) (6352313/250000000) pt137.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-102795267/156250000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5941113623/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-8050249143/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-753564717/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1983612909/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-5193711/31250000) := imul_px (-1983612909/10000000000) (-5193711/31250000) hp11 hc11 (by norm_num)
  have hi11 : (-97089697/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-2108047809/10000000000) := imul_px (-97089697/400000000) (-2108047809/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-3090383881/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-3764279/200000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1688856297/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-970491929/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_nx (88225289/10000000000) (1545191941/10000000000) hM hS11 (by norm_num)
  have e2 := imul_px (-99989088909/10000000000) (-14331773259/2500000000) hT hI11 (by norm_num)
  have e3 := icmul (-21819741999/10000000000) (-57130821/31250000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-121720605619/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-14812752763/2000000000) := iadd (-121720605619/10000000000) (-14812752763/2000000000) (iadd (-4995043181/500000000) (-11156380219/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-45741705377/10000000000) (-2779456041/10000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (909836183/5000000000) (1688856297/5000000000) hM hI11 (by norm_num)
  have f3 := icmul (-1067986667/400000000) (-23188525899/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (-3241361509/1250000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (5525134567/2500000000) := isub (-3241361509/1250000000) (5525134567/2500000000) (isub (-49119417971/10000000000) (-4599128407/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (15581133/200000000) (198361291/2000000000) hM hr11 (by norm_num)
  have u2 := imul_px (-17963174181/5000000000) (-6226133843/2000000000) hT hi11 (by norm_num)
  have hY := iadd (-549176433/156250000) (-753471569/250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-29360053883/10000000000) (-24543458409/10000000000) hT hr11 (by norm_num)
  have v2 := imul_nx (98814741/1000000000) (1213621213/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-3821709387/1250000000) (-25531605819/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2193441683621/10000000000) (-54578614193/250000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (9250813803/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (36283590259/1000000000) (435093923877/10000000000) hw hr11 (by norm_num)
  have g2 := imul_px (-2245396773/10000000000) (0) hwi hi11 (by norm_num)
  have hZ := iadd (360590505817/10000000000) (435093923877/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-229375421/1250000000) (0) hwi hr11 (by norm_num)
  have g4 := imul_nx (460217312271/10000000000) (4259211769/80000000) hw hi11 (by norm_num)
  have hZI := isub (-534236474493/10000000000) (-460217312271/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-103919427983/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-53193951869/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-8606167591/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (33900881027/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (53193951869/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (53193951869/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 11 σ t (1/2) (17/32) (56837/3840) (5058523/16777216) (53193951869/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

end RB2_H1_c0
end EM

#print axioms EM.RB2_H1_c0.tile0
#print axioms EM.RB2_H1_c0.tile1
#print axioms EM.RB2_H1_c0.tile2
#print axioms EM.RB2_H1_c0.tile3
#print axioms EM.RB2_H1_c0.tile4
#print axioms EM.RB2_H1_c0.tile5
#print axioms EM.RB2_H1_c0.tile6
#print axioms EM.RB2_H1_c0.tile7
