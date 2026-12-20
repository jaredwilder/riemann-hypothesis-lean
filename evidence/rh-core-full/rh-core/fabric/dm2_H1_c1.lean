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
namespace RB2_H1_c1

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

theorem pt0 : ((-3400992927/5000000000) ≤ Real.cos (8119/2048) ∧ Real.cos (8119/2048) ≤ (-6801985853/10000000000)) ∧ ((-45814243/62500000) ≤ Real.sin (8119/2048) ∧ Real.sin (8119/2048) ≤ (-7330278879/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-8606820329/10000000000) ≤ Real.cos (941/256) ∧ Real.cos (941/256) ≤ (-1075852541/1250000000)) ∧ ((-5091428467/10000000000) ≤ Real.sin (941/256) ∧ Real.sin (941/256) ≤ (-2545714233/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-93911139/1250000000) ≤ Real.cos (3371/2048) ∧ Real.cos (3371/2048) ≤ (-751289111/10000000000)) ∧ ((9971738297/10000000000) ≤ Real.sin (3371/2048) ∧ Real.sin (3371/2048) ≤ (4985869149/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((2303479549/10000000000) ≤ Real.cos (10127/2048) ∧ Real.cos (10127/2048) ≤ (46069591/200000000)) ∧ ((-9731083289/10000000000) ≤ Real.sin (10127/2048) ∧ Real.sin (10127/2048) ≤ (-1216385411/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((2117590249/10000000000) ≤ Real.cos (695/512) ∧ Real.cos (695/512) ≤ (8470361/40000000)) ∧ ((9773219097/10000000000) ≤ Real.sin (695/512) ∧ Real.sin (695/512) ≤ (4886609549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4400703507/5000000000) ≤ Real.cos (7447/2048) ∧ Real.cos (7447/2048) ≤ (-8801407013/10000000000)) ∧ ((-18543473/39062500) ≤ Real.sin (7447/2048) ∧ Real.sin (7447/2048) ≤ (-4747129087/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((3910294027/5000000000) ≤ Real.cos (5745/1024) ∧ Real.cos (5745/1024) ≤ (1564117611/2000000000)) ∧ ((-6232046413/10000000000) ≤ Real.sin (5745/1024) ∧ Real.sin (5745/1024) ≤ (-1558011603/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 18 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 17 32 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((962269493/2000000000) ≤ Real.cos (2189/2048) ∧ Real.cos (2189/2048) ≤ (2405673733/5000000000)) ∧ ((4383233269/5000000000) ≤ Real.sin (2189/2048) ∧ Real.sin (2189/2048) ≤ (8766466539/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 18 32 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 17 32 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-2175574411/2500000000) ≤ Real.cos (5379/2048) ∧ Real.cos (5379/2048) ≤ (-8702297643/10000000000)) ∧ ((4926460769/10000000000) ≤ Real.sin (5379/2048) ∧ Real.sin (5379/2048) ≤ (492646077/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 18 32 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 17 32 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1325666007/2000000000) ≤ Real.cos (8167/2048) ∧ Real.cos (8167/2048) ≤ (-3314165017/5000000000)) ∧ ((-7487672599/10000000000) ≤ Real.sin (8167/2048) ∧ Real.sin (8167/2048) ≤ (-3743836299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 9 16 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 8 16 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1051499799/1250000000) ≤ Real.cos (1901/512) ∧ Real.cos (1901/512) ≤ (-8411998391/10000000000)) ∧ ((-5407243573/10000000000) ≤ Real.sin (1901/512) ∧ Real.sin (1901/512) ≤ (-1351810893/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 9 16 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 8 16 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-304429487/2500000000) ≤ Real.cos (3467/2048) ∧ Real.cos (3467/2048) ≤ (-1217717947/10000000000)) ∧ ((4962790621/5000000000) ≤ Real.sin (3467/2048) ∧ Real.sin (3467/2048) ≤ (9925581243/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 9 16 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 8 16 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((2831939269/10000000000) ≤ Real.cos (10239/2048) ∧ Real.cos (10239/2048) ≤ (283193927/1000000000)) ∧ ((-9590626673/10000000000) ≤ Real.sin (10239/2048) ∧ Real.sin (10239/2048) ≤ (-599414167/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 9 16 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 8 16 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((60893343/400000000) ≤ Real.cos (363/256) ∧ Real.cos (363/256) ≤ (190291697/1250000000)) ∧ ((9883445779/10000000000) ≤ Real.sin (363/256) ∧ Real.sin (363/256) ≤ (494172289/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 9 16 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 8 16 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-1693919511/2000000000) ≤ Real.cos (3791/1024) ∧ Real.cos (3791/1024) ≤ (-4234798777/5000000000)) ∧ ((-5316570067/10000000000) ≤ Real.sin (3791/1024) ∧ Real.sin (3791/1024) ≤ (-2658285033/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 9 16 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 8 16 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((8239093913/10000000000) ≤ Real.cos (5817/1024) ∧ Real.cos (5817/1024) ≤ (4119546957/5000000000)) ∧ ((-708401937/1250000000) ≤ Real.sin (5817/1024) ∧ Real.sin (5817/1024) ≤ (-1133443099/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 9 16 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 8 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((259253941/625000000) ≤ Real.cos (2341/2048) ∧ Real.cos (2341/2048) ≤ (4148063057/10000000000)) ∧ ((4549548683/5000000000) ≤ Real.sin (2341/2048) ∧ Real.sin (2341/2048) ≤ (9099097367/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 9 16 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 8 16 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9058174579/10000000000) ≤ Real.cos (2769/1024) ∧ Real.cos (2769/1024) ≤ (-4529087289/5000000000)) ∧ ((4236681873/10000000000) ≤ Real.sin (2769/1024) ∧ Real.sin (2769/1024) ≤ (2118340937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 9 16 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 8 16 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-2805399231/5000000000) ≤ Real.cos (8431/2048) ∧ Real.cos (8431/2048) ≤ (-5610798461/10000000000)) ∧ ((-1655523369/2000000000) ≤ Real.sin (8431/2048) ∧ Real.sin (8431/2048) ≤ (-2069404211/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 9 16 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 8 16 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((3195673839/5000000000) ≤ Real.cos (11071/2048) ∧ Real.cos (11071/2048) ≤ (6391347679/10000000000)) ∧ ((-7690947591/10000000000) ≤ Real.sin (11071/2048) ∧ Real.sin (11071/2048) ≤ (-769094759/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 9 16 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 8 16 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((1190952021/1250000000) ≤ Real.cos (79/256) ∧ Real.cos (79/256) ≤ (9527616169/10000000000)) ∧ ((3037191161/10000000000) ≤ Real.sin (79/256) ∧ Real.sin (79/256) ≤ (1518595581/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 9 16 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 8 16 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((163323097/1000000000) ≤ Real.cos (2881/2048) ∧ Real.cos (2881/2048) ≤ (1633230971/10000000000)) ∧ ((9865726359/10000000000) ≤ Real.sin (2881/2048) ∧ Real.sin (2881/2048) ≤ (246643159/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 9 16 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 8 16 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 10 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 9 16 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 10 16 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 9 16 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 10 16 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 9 16 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-195705709/312500000) ≤ Real.cos (8265/2048) ∧ Real.cos (8265/2048) ≤ (-6262582687/10000000000)) ∧ ((-7796156623/10000000000) ≤ Real.sin (8265/2048) ∧ Real.sin (8265/2048) ≤ (-3898078311/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 10 16 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 9 16 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-1783643703/2500000000) ≤ Real.cos (1003/256) ∧ Real.cos (1003/256) ≤ (-7134574811/10000000000)) ∧ ((-218968289/312500000) ≤ Real.sin (1003/256) ∧ Real.sin (1003/256) ≤ (-7006985247/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 11 16 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 10 16 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-4480329419/5000000000) ≤ Real.cos (461/128) ∧ Real.cos (461/128) ≤ (-8960658837/10000000000)) ∧ ((-1109802719/2500000000) ≤ Real.sin (461/128) ∧ Real.sin (461/128) ≤ (-35513687/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 11 16 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 10 16 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((185491691/10000000000) ≤ Real.cos (3179/2048) ∧ Real.cos (3179/2048) ≤ (46372923/2500000000)) ∧ ((9998279493/10000000000) ≤ Real.sin (3179/2048) ∧ Real.sin (3179/2048) ≤ (4999139747/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 11 16 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 10 16 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((1237189917/10000000000) ≤ Real.cos (9905/2048) ∧ Real.cos (9905/2048) ≤ (618594959/5000000000)) ∧ ((-1240396617/1250000000) ≤ Real.sin (9905/2048) ∧ Real.sin (9905/2048) ≤ (-1984634587/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 11 16 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 10 16 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((3282668877/10000000000) ≤ Real.cos (633/512) ∧ Real.cos (633/512) ≤ (1641334439/5000000000)) ∧ ((9445850149/10000000000) ≤ Real.sin (633/512) ∧ Real.sin (633/512) ≤ (188917003/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 11 16 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 10 16 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-467366361/500000000) ≤ Real.cos (3589/1024) ∧ Real.cos (3589/1024) ≤ (-9347327219/10000000000)) ∧ ((-3553515703/10000000000) ≤ Real.sin (3589/1024) ∧ Real.sin (3589/1024) ≤ (-1776757851/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 11 16 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 10 16 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((859179907/1250000000) ≤ Real.cos (11203/2048) ∧ Real.cos (11203/2048) ≤ (6873439257/10000000000)) ∧ ((-7263321059/10000000000) ≤ Real.sin (11203/2048) ∧ Real.sin (11203/2048) ≤ (-3631660529/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 11 16 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 10 16 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((6054937847/10000000000) ≤ Real.cos (1885/2048) ∧ Real.cos (1885/2048) ≤ (756867231/1250000000)) ∧ ((397925017/500000000) ≤ Real.sin (1885/2048) ∧ Real.sin (1885/2048) ≤ (7958500341/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 11 16 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 10 16 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-7835724339/10000000000) ≤ Real.cos (5061/2048) ∧ Real.cos (5061/2048) ≤ (-3917862169/5000000000)) ∧ ((6213004433/10000000000) ≤ Real.sin (5061/2048) ∧ Real.sin (5061/2048) ≤ (3106502217/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 11 16 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 10 16 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-7438776013/10000000000) ≤ Real.cos (7933/2048) ∧ Real.cos (7933/2048) ≤ (-1859694003/2500000000)) ∧ ((-835394849/1250000000) ≤ Real.sin (7933/2048) ∧ Real.sin (7933/2048) ≤ (-6683158791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (11/16) 11 16 (1613363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 10 16 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-139368083/200000000) ≤ Real.cos (1009/256) ∧ Real.cos (1009/256) ≤ (-6968404149/10000000000)) ∧ ((-7172262099/10000000000) ≤ Real.sin (1009/256) ∧ Real.sin (1009/256) ≤ (-3586131049/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-70318329/80000000) ≤ Real.cos (1863/512) ∧ Real.cos (1863/512) ≤ (-2197447781/2500000000)) ∧ ((-476860273/1000000000) ≤ Real.sin (1863/512) ∧ Real.sin (1863/512) ≤ (-4768602729/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((-283209797/10000000000) ≤ Real.cos (3275/2048) ∧ Real.cos (3275/2048) ≤ (-70802449/2500000000)) ∧ ((4997994403/5000000000) ≤ Real.sin (3275/2048) ∧ Real.sin (3275/2048) ≤ (9995988807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((443234537/2500000000) ≤ Real.cos (313/64) ∧ Real.cos (313/64) ≤ (1772938149/10000000000)) ∧ ((-9841579667/10000000000) ≤ Real.sin (313/64) ∧ Real.sin (313/64) ≤ (-4920789833/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((2705086369/10000000000) ≤ Real.cos (83/64) ∧ Real.cos (83/64) ≤ (270508637/1000000000)) ∧ ((240679387/250000000) ≤ Real.sin (83/64) ∧ Real.sin (83/64) ≤ (9627175481/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((-2273238933/2500000000) ≤ Real.cos (7313/2048) ∧ Real.cos (7313/2048) ≤ (-9092955731/10000000000)) ∧ ((-416150887/1000000000) ≤ Real.sin (7313/2048) ∧ Real.sin (7313/2048) ≤ (-4161508869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((1841684299/2500000000) ≤ Real.cos (11347/2048) ∧ Real.cos (11347/2048) ≤ (7366737197/10000000000)) ∧ ((-6762483499/10000000000) ≤ Real.sin (11347/2048) ∧ Real.sin (11347/2048) ≤ (-3381241749/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((2724070551/5000000000) ≤ Real.cos (2037/2048) ∧ Real.cos (2037/2048) ≤ (5448141103/10000000000)) ∧ ((2096392117/2500000000) ≤ Real.sin (2037/2048) ∧ Real.sin (2037/2048) ≤ (8385568469/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((-8293994299/10000000000) ≤ Real.cos (1305/512) ∧ Real.cos (1305/512) ≤ (-4146997149/5000000000)) ∧ ((1396640133/2500000000) ≤ Real.sin (1305/512) ∧ Real.sin (1305/512) ≤ (5586560533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-110187089/156250000) ≤ Real.cos (503/128) ∧ Real.cos (503/128) ≤ (-1410394739/2000000000)) ∧ ((-7090110507/10000000000) ≤ Real.sin (503/128) ∧ Real.sin (503/128) ≤ (-3545055253/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 12 16 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 11 16 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-4438376483/5000000000) ≤ Real.cos (3707/1024) ∧ Real.cos (3707/1024) ≤ (-1775350593/2000000000)) ∧ ((-184187977/400000000) ≤ Real.sin (3707/1024) ∧ Real.sin (3707/1024) ≤ (-143896857/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 12 16 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 11 16 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-1954899/400000000) ≤ Real.cos (3227/2048) ∧ Real.cos (3227/2048) ≤ (-24436237/5000000000)) ∧ ((9999880573/10000000000) ≤ Real.sin (3227/2048) ∧ Real.sin (3227/2048) ≤ (4999940287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 12 16 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 11 16 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((1508030383/10000000000) ≤ Real.cos (9961/2048) ∧ Real.cos (9961/2048) ≤ (94251899/625000000)) ∧ ((-617852393/625000000) ≤ Real.sin (9961/2048) ∧ Real.sin (9961/2048) ≤ (-9885638287/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 12 16 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 11 16 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((2995250063/10000000000) ≤ Real.cos (1297/1024) ∧ Real.cos (1297/1024) ≤ (187203129/625000000)) ∧ ((19081769/20000000) ≤ Real.sin (1297/1024) ∧ Real.sin (1297/1024) ≤ (9540884501/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 12 16 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 11 16 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-9224209077/10000000000) ≤ Real.cos (3623/1024) ∧ Real.cos (3623/1024) ≤ (-2306052269/2500000000)) ∧ ((-482732569/1250000000) ≤ Real.sin (3623/1024) ∧ Real.sin (3623/1024) ≤ (-3861860551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 12 16 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 11 16 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((1781122643/2500000000) ≤ Real.cos (11275/2048) ∧ Real.cos (11275/2048) ≤ (7124490573/10000000000)) ∧ ((-438577397/625000000) ≤ Real.sin (11275/2048) ∧ Real.sin (11275/2048) ≤ (-7017238351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 12 16 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 11 16 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((5755501987/10000000000) ≤ Real.cos (1961/2048) ∧ Real.cos (1961/2048) ≤ (1438875497/2500000000)) ∧ ((15972001/19531250) ≤ Real.sin (1961/2048) ∧ Real.sin (1961/2048) ≤ (8177664513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 12 16 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 11 16 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((-50434361/62500000) ≤ Real.cos (1285/512) ∧ Real.cos (1285/512) ≤ (-8069497759/10000000000)) ∧ ((5906200631/10000000000) ≤ Real.sin (1285/512) ∧ Real.sin (1285/512) ≤ (738275079/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 12 16 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((10:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (1722623/8388608) :=
  rpow_hi 10 (by norm_num) (11/16) 11 16 (1722623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((-839452383/1250000000) ≤ Real.cos (8143/2048) ∧ Real.cos (8143/2048) ≤ (-6715619063/10000000000)) ∧ ((-7409484503/10000000000) ≤ Real.sin (8143/2048) ∧ Real.sin (8143/2048) ≤ (-3704742251/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((-4255437183/5000000000) ≤ Real.cos (3783/1024) ∧ Real.cos (3783/1024) ≤ (-1702174873/2000000000)) ∧ ((-5250239761/10000000000) ≤ Real.sin (3783/1024) ∧ Real.sin (3783/1024) ≤ (-65627997/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((-492386997/5000000000) ≤ Real.cos (3419/2048) ∧ Real.cos (3419/2048) ≤ (-984773993/10000000000)) ∧ ((2487848219/2500000000) ≤ Real.sin (3419/2048) ∧ Real.sin (3419/2048) ≤ (9951392877/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((2568669621/10000000000) ≤ Real.cos (10183/2048) ∧ Real.cos (10183/2048) ≤ (1284334811/5000000000)) ∧ ((-2416116931/2500000000) ≤ Real.sin (10183/2048) ∧ Real.sin (10183/2048) ≤ (-9664467723/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((182079621/1000000000) ≤ Real.cos (1421/1024) ∧ Real.cos (1421/1024) ≤ (1820796211/10000000000)) ∧ ((9832837899/10000000000) ≤ Real.sin (1421/1024) ∧ Real.sin (1421/1024) ≤ (98328379/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((-4319482677/5000000000) ≤ Real.cos (7515/2048) ∧ Real.cos (7515/2048) ≤ (-8638965353/10000000000)) ∧ ((-5036693123/10000000000) ≤ Real.sin (7515/2048) ∧ Real.sin (7515/2048) ≤ (-2518346561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((8034805829/10000000000) ≤ Real.cos (5781/1024) ∧ Real.cos (5781/1024) ≤ (803480583/1000000000)) ∧ ((-744163701/1250000000) ≤ Real.sin (5781/1024) ∧ Real.sin (5781/1024) ≤ (-5953309607/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((896558309/2000000000) ≤ Real.cos (2265/2048) ∧ Real.cos (2265/2048) ≤ (2241395773/5000000000)) ∧ ((558683511/625000000) ≤ Real.sin (2265/2048) ∧ Real.sin (2265/2048) ≤ (8938936177/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((-88880501/100000000) ≤ Real.cos (5459/2048) ∧ Real.cos (5459/2048) ≤ (-8888050099/10000000000)) ∧ ((4582855597/10000000000) ≤ Real.sin (5459/2048) ∧ Real.sin (5459/2048) ≤ (2291427799/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((-5941569319/10000000000) ≤ Real.cos (2087/512) ∧ Real.cos (2087/512) ≤ (-2970784659/5000000000)) ∧ ((-8043491409/10000000000) ≤ Real.sin (2087/512) ∧ Real.sin (2087/512) ≤ (-502718213/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (85061/5760) ≤ t) (h4 : t ≤ (56837/3840)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (85061/5760) ≤ t ∧ t ≤ (56837/3840) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (3275544018085016103/320000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19698203150768061029/1920000000000000000) := imul_nn (3275544018085016103/320000000000000000) (19698203150768061029/1920000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2072203/524288) (2084725/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (8119/2048) (6261/524288) (by norm_num) hx2
  have hc2r : (-861190423/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-671396331/1000000000) := cos_encl2 _ (8119/2048) (isub (-861190423/1250000000) (-671396331/1000000000) (imul_py (-3400992927/5000000000) (-170037521/250000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-8753753/1000000000) (8753753/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-3705753791/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3624263747/5000000000) := sin_encl2 _ (8119/2048) (iadd (-3705753791/5000000000) (-3624263747/5000000000) (imul_py (-45814243/62500000) (-1832439049/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-40614351/5000000000) (40614351/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-861190423/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-671396331/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-3705753791/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3624263747/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4767240771/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-227310493/500000000) := imul_px (-4767240771/10000000000) (-227310493/500000000) hp2 hc2 (by norm_num)
  have hi2 : (-5128430393/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4908178023/10000000000) := imul_px (-5128430393/10000000000) (-4908178023/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (5232759229/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (272689507/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5128430393/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4908178023/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (46724529943159413929/2880000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62441826651079896163/3840000000000000000) := imul_nn (46724529943159413929/2880000000000000000) (62441826651079896163/3840000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1917341/524288) (1936995/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (941/256) (9827/524288) (by norm_num) hx3
  have hc3r : (-1740450319/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-850987719/1000000000) := cos_encl2 _ (941/256) (isub (-1740450319/2000000000) (-850987719/1000000000) (imul_py (-8606820329/10000000000) (-1075663557/1250000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-47715633/5000000000) (47715633/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2626375267/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-123230301/250000000) := sin_encl2 _ (941/256) (iadd (-2626375267/5000000000) (-123230301/250000000) (imul_py (-5091428467/10000000000) (-5090534107/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-161322067/10000000000) (161322067/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1740450319/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-850987719/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2626375267/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-123230301/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4854685423/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4587145173/10000000000) := imul_px (-4854685423/10000000000) (-4587145173/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2930327993/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-664257859/2500000000) := imul_px (-2930327993/10000000000) (-664257859/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (189036903/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (866644967/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-4029379193/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-7565209459/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19653264108523281073/960000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3939640630151088643/192000000000000000) := imul_nn (19653264108523281073/960000000000000000) (3939640630151088643/192000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1701401/1048576) (1750503/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3371/2048) (24551/1048576) (by norm_num) hx4
  have hc4r : (-61547749/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-51760831/1000000000) := cos_encl2 _ (3371/2048) (isub (-61547749/625000000) (-51760831/1000000000) (imul_py (-93911139/1250000000) (-375541591/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-29184359/1250000000) (29184359/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9951414619/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (399573149/400000000) := sin_encl2 _ (3371/2048) (iadd (9951414619/10000000000) (399573149/400000000) (imul_nn (4984502523/5000000000) (4985869149/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-17590427/10000000000) (17590427/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-61547749/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-51760831/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9951414619/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (399573149/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-117876689/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-11866219/500000000) := imul_px (-117876689/2500000000) (-11866219/500000000) hp4 hc4 (by norm_num)
  have hi4 : (912548453/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1195727111/2500000000) := imul_nn (912548453/2000000000) (1195727111/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (-1868659/200000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (629320587/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3496016121/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-556460203/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45633466089825872729/1920000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9147562262906752663/384000000000000000) := imul_nn (45633466089825872729/1920000000000000000) (9147562262906752663/384000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1289073/262144) (1303439/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (10127/2048) (7183/262144) (by norm_num) hx5
  have hc5r : (2035973681/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (642530169/2500000000) := cos_encl2 _ (10127/2048) (isub (2035973681/10000000000) (642530169/2500000000) (imul_nn (2302614807/10000000000) (46069591/200000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-133320563/5000000000) (133320563/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1958840173/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9664312599/10000000000) := sin_encl2 _ (10127/2048) (iadd (-1958840173/2000000000) (-9664312599/10000000000) (imul_py (-9731083289/10000000000) (-389097207/400000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-7889697/1250000000) (7889697/1250000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (2035973681/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (642530169/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1958840173/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9664312599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (20584549/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (109301427/1000000000) := imul_nn (20584549/250000000) (109301427/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1041313099/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-3908410371/10000000000) := imul_px (-1041313099/2500000000) (-3908410371/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (72994901/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1722334857/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7661268517/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3345355693/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (152408852211928139381/5760000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20367646590513109393/768000000000000000) := imul_nn (152408852211928139381/5760000000000000000) (20367646590513109393/768000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (173949/131072) (181891/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (695/512) (3971/131072) (by norm_num) hx6
  have hc6r : (910262893/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2413682879/10000000000) := cos_encl2 _ (695/512) (isub (910262893/5000000000) (2413682879/10000000000) (imul_nn (423323683/2000000000) (8470361/40000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-296092629/10000000000) (296092629/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9704578633/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4918687151/5000000000) := sin_encl2 _ (695/512) (iadd (9704578633/10000000000) (4918687151/5000000000) (imul_nn (9768733837/10000000000) (4886609549/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-16038801/2500000000) (16038801/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (910262893/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2413682879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9704578633/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4918687151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (332243577/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (465862277/5000000000) := imul_nn (332243577/5000000000) (465862277/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1771072921/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (189870079/500000000) := imul_nn (1771072921/5000000000) (189870079/500000000) hp6 hs6 (by norm_num)
  have hS6 : (348609041/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2654059411/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-164764907/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1446654903/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (165521063188714532119/5760000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (9216641261825622229/320000000000000000) := imul_nn (165521063188714532119/5760000000000000000) (9216641261825622229/320000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3778221/1048576) (3847507/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (7447/2048) (34643/1048576) (by norm_num) hx7
  have hc7r : (-8958243327/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-34559069/40000000) := cos_encl2 _ (7447/2048) (isub (-8958243327/10000000000) (-34559069/40000000) (imul_py (-4400703507/5000000000) (-8796603563/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-156836313/10000000000) (156836313/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-6297389/12500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-890751237/2000000000) := sin_encl2 _ (7447/2048) (iadd (-6297389/12500000) (-890751237/2000000000) (imul_py (-18543473/39062500) (-4744538297/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-9086941/312500000) (9086941/312500000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-8958243327/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-34559069/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-6297389/12500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-890751237/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-3186138671/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2891573447/10000000000) := imul_px (-3186138671/10000000000) (-2891573447/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-447952883/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-745295721/5000000000) := imul_px (-447952883/2500000000) (-745295721/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (-1791702507/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (-59378509/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5910934207/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-68498457/156250000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (176879376976748997961/5760000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118189218904507480499/3840000000000000000) := imul_nn (176879376976748997961/5760000000000000000) (118189218904507480499/3840000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5845807/1048576) (5919953/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5745/1024) (37073/1048576) (by norm_num) hx8
  have hc8r : (3797681291/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2010231399/2500000000) := cos_encl2 _ (5745/1024) (isub (3797681291/5000000000) (2010231399/2500000000) (imul_nn (7815700123/10000000000) (1564117611/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-220337541/10000000000) (220337541/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3254273873/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5951649999/10000000000) := sin_encl2 _ (5745/1024) (iadd (-3254273873/5000000000) (-5951649999/10000000000) (imul_py (-6232046413/10000000000) (-1557037833/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-276501333/10000000000) (276501333/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (3797681291/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2010231399/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3254273873/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5951649999/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1179044549/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (133201679/500000000) := imul_nn (1179044549/5000000000) (133201679/500000000) hp8 hc8 (by norm_num)
  have hi8 : (-2156342519/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-369554997/2000000000) := imul_px (-2156342519/10000000000) (-369554997/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (566386591/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (303314943/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4033638363/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-6231676233/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (46724529943179148081/1440000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124883653302109377907/3840000000000000000) := imul_nn (46724529943179148081/1440000000000000000) (124883653302109377907/3840000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (540887/524288) (579881/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (2189/2048) (19497/524288) (by norm_num) hx9
  have hc9r : (280126061/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (513735111/1000000000) := cos_encl2 _ (2189/2048) (isub (280126061/625000000) (513735111/1000000000) (imul_nn (240401031/500000000) (2405673733/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-81500911/2500000000) (81500911/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (536342659/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (894538889/1000000000) := sin_encl2 _ (2189/2048) (iadd (536342659/625000000) (894538889/1000000000) (imul_nn (1752080979/2000000000) (8766466539/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-178922351/10000000000) (178922351/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (280126061/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (513735111/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (536342659/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (894538889/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (325575591/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1598814517/10000000000) := imul_nn (325575591/2500000000) (1598814517/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (49868999/200000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (347991049/1250000000) := imul_nn (49868999/200000000) (347991049/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (373737791/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4025334061/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-696728347/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3447747841/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (19586019059508692971/576000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (21812004821758881851/640000000000000000) := imul_nn (19586019059508692971/576000000000000000) (21812004821758881851/640000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (2713269/1048576) (2794827/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (5379/2048) (40779/1048576) (by norm_num) hx10
  have hc10r : (-8893887137/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8504127371/10000000000) := cos_encl2 _ (5379/2048) (isub (-8893887137/10000000000) (-8504127371/10000000000) (imul_py (-2175574411/2500000000) (-8491911/9765625) pt24.1 hd10.1 (by norm_num)) (imul_px (-191589493/10000000000) (191589493/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4584303967/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (42119137/80000000) := sin_encl2 _ (5379/2048) (iadd (4584303967/10000000000) (42119137/80000000) (imul_nn (2461367661/5000000000) (492646077/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-67686271/2000000000) (67686271/2000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-8893887137/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8504127371/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4584303967/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (42119137/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-2617229427/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-582196383/2500000000) := imul_px (-2617229427/10000000000) (-582196383/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (627687021/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1549314759/10000000000) := imul_nn (627687021/5000000000) (1549314759/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-93567559/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1696548529/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-2159226367/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-949216541/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_nx (-795257123/10000000000) (350878347/10000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-63918723449/10000000000) (-3504397057/1250000000) hT hI10 (by norm_num)
  have e3 := icmul (-2617229427/1000000000) (-582196383/250000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-45443137421/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (-50972153429/10000000000) := iadd (-45443137421/5000000000) (-50972153429/10000000000) (iadd (-16178495143/2500000000) (-27684298109/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-692460853/625000000) (25111127277/10000000000) hT hS10 (by norm_num)
  have f2 := imul_nx (830564473/10000000000) (12651717/62500000) hM hI10 (by norm_num)
  have f3 := icmul (627687021/500000000) (1549314759/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (-14298397979/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (732926399/625000000) := isub (-14298397979/5000000000) (732926399/625000000) (isub (-818978023/625000000) (6070140701/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (101884367/1000000000) (613413147/5000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (9269389877/5000000000) (22931875771/10000000000) hT hi10 (by norm_num)
  have hY := iadd (152793933/78125000) (4831740413/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-38738403371/10000000000) (-8597605301/2500000000) hT hr10 (by norm_num)
  have v2 := imul_py (-363120647/5000000000) (-549226143/10000000000) hM hi10 (by norm_num)
  have hYI := isub (-9547294307/2500000000) (-3366417991/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2193422152371/10000000000) (-218312503647/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (9229709201/10000000000) (3700325521/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (508402999947/10000000000) (287034450151/5000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (579336867/5000000000) (358310559/1250000000) hwi hi10 (by norm_num)
  have hZ := iadd (509561673681/10000000000) (288467692387/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2421150211/5000000000) (-85976053/400000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-339830131339/10000000000) (-137031925061/5000000000) hw hi10 (by norm_num)
  have hZI := isub (2692215497/100000000) (168840365007/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-19743855719/2000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (-55943170267/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-9521193089/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (16817708541/5000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (55943170267/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_neg (d := (55943170267/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 10 σ t (17/32) (9/16) (56837/3840) (4937079/16777216) (55943170267/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (56837/3840) ≤ t) (h4 : t ≤ (8545/576)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56837/3840) ≤ t ∧ t ≤ (8545/576) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2r : (6566067716905446453/640000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (592294265789232653/57600000000000000) := imul_nn (6566067716905446453/640000000000000000) (592294265789232653/57600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4169015/1048576) (4193993/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8167/2048) (12489/1048576) (by norm_num) hx2
  have hc2r : (-13435023/20000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3269339213/5000000000) := cos_encl2 _ (8167/2048) (isub (-13435023/20000000) (-3269339213/5000000000) (imul_py (-1325666007/2000000000) (-6627859891/10000000000) pt27.1 hd2.1 (by norm_num)) (imul_nx (-17836293/2000000000) (17836293/2000000000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7566618917/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-463012199/625000000) := sin_encl2 _ (8167/2048) (iadd (-7566618917/10000000000) (-463012199/625000000) (imul_py (-7487672599/10000000000) (-3743570751/5000000000) pt27.2 hd2.1 (by norm_num)) (imul_nx (-39473159/5000000000) (39473159/5000000000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-13435023/20000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3269339213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7566618917/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-463012199/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-949999811/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4427519627/10000000000) := imul_px (-949999811/2000000000) (-4427519627/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-5350408809/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-5016293423/10000000000) := imul_px (-5350408809/10000000000) (-5016293423/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1050000189/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5572480373/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5350408809/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-5016293423/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp31 rp32 h1 h2
  have hx3r : (31220913325488197993/1920000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1877528401335319291/115200000000000000) := imul_nn (31220913325488197993/1920000000000000000) (1877528401335319291/115200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (3873607/1048576) (3912889/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1901/512) (19641/1048576) (by norm_num) hx3
  have hc3r : (-4256641053/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4154619491/5000000000) := cos_encl2 _ (1901/512) (isub (-4256641053/5000000000) (-4154619491/5000000000) (imul_py (-1051499799/1250000000) (-1051315337/1250000000) pt30.1 hd3.1 (by norm_num)) (imul_nx (-50641857/5000000000) (50641857/5000000000) pt30.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2782404851/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-164022777/312500000) := sin_encl2 _ (1901/512) (iadd (-2782404851/5000000000) (-164022777/312500000) (imul_py (-5407243573/10000000000) (-5406294993/10000000000) pt30.2 hd3.1 (by norm_num)) (imul_nx (-157566129/10000000000) (157566129/10000000000) pt30.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4256641053/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4154619491/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2782404851/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-164022777/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-98302943/200000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2239496801/5000000000) := imul_px (-98302943/200000000) (-2239496801/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-3212845317/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2829263071/10000000000) := imul_px (-3212845317/10000000000) (-2829263071/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (66970759/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1093486771/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-4281627063/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-3922778247/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp34 rp35 h1 h2
  have hx4r : (13132135433819702641/640000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (118458853157770651/5760000000000000) := imul_nn (13132135433819702641/640000000000000000) (118458853157770651/5760000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (54703/32768) (56241/32768) hx4r (by norm_num)
  have hd4 := dtrig _ (3467/2048) (769/32768) (by norm_num) hx4
  have hc4r : (-90665729/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-984448903/10000000000) := cos_encl2 _ (3467/2048) (isub (-90665729/625000000) (-984448903/10000000000) (imul_py (-304429487/2500000000) (-1217382619/10000000000) pt33.1 hd4.1 (by norm_num)) (imul_px (-58233429/2500000000) (58233429/2500000000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1236783821/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (995415867/1000000000) := sin_encl2 _ (3467/2048) (iadd (1236783821/1250000000) (995415867/1000000000) (imul_nn (1984569599/2000000000) (9925581243/10000000000) pt33.2 hd4.1 (by norm_num)) (imul_nx (-28577427/10000000000) (28577427/10000000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-90665729/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-984448903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1236783821/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (995415867/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-145065201/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-112842917/2500000000) := imul_px (-145065201/2000000000) (-112842917/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4536541611/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2488540261/5000000000) := imul_nn (4536541611/10000000000) (2488540261/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (-39047221/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (642115103/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-805342503/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-717118993/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp37 rp38 h1 h2
  have hx5r : (30491874209654637593/1280000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (275052939235139791/11520000000000000) := imul_nn (30491874209654637593/1280000000000000000) (275052939235139791/11520000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (5213749/1048576) (5270987/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (10239/2048) (28619/1048576) (by norm_num) hx5
  have hc5r : (2569125543/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3093698213/10000000000) := cos_encl2 _ (10239/2048) (isub (2569125543/10000000000) (3093698213/10000000000) (imul_nn (1415442243/5000000000) (283193927/1000000000) pt36.1 hd5.1 (by norm_num)) (imul_nx (-261758943/10000000000) (261758943/10000000000) pt36.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9667919373/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9509761851/10000000000) := sin_encl2 _ (10239/2048) (iadd (-9667919373/10000000000) (-9509761851/10000000000) (imul_py (-9590626673/10000000000) (-9587054551/10000000000) pt36.2 hd5.1 (by norm_num)) (imul_px (-772927/100000000) (772927/100000000) pt36.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (2569125543/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3093698213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9667919373/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9509761851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1038997529/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (691772219/5000000000) := imul_nn (1038997529/10000000000) (691772219/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-4323626661/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-961476863/2500000000) := imul_px (-4323626661/10000000000) (-961476863/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (648525319/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2025659541/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1043792397/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-104912241/156250000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp40 rp41 h1 h2
  have hx6r : (101838232952461876277/3840000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (612423386582453401/23040000000000000) := imul_nn (101838232952461876277/3840000000000000000) (612423386582453401/23040000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (727517/524288) (759331/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (363/256) (15907/524288) (by norm_num) hx6
  have hc6r : (122176723/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (911099623/5000000000) := cos_encl2 _ (363/256) (isub (122176723/1000000000) (911099623/5000000000) (imul_nn (15216329/100000000) (190291697/1250000000) pt39.1 hd6.1 (by norm_num)) (imul_px (-29986567/1000000000) (29986567/1000000000) pt39.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9832708889/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4964816839/5000000000) := sin_encl2 _ (363/256) (iadd (9832708889/10000000000) (4964816839/5000000000) (imul_nn (9878896787/10000000000) (494172289/500000000) pt39.2 hd6.1 (by norm_num)) (imul_px (-23093949/5000000000) (23093949/5000000000) pt39.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (122176723/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (911099623/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9832708889/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4964816839/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (222970923/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (185977493/2500000000) := imul_nn (222970923/5000000000) (185977493/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (71778261/200000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2026878653/5000000000) := imul_nn (71778261/200000000) (2026878653/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (218893433/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2769569513/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2380713063/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1330313059/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7r : (110599695141803739223/3840000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (277130037061421053/9600000000000000) := imul_nn (110599695141803739223/3840000000000000000) (277130037061421053/9600000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3847497/1048576) (3916471/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3791/1024) (34487/1048576) (by norm_num) hx7
  have hc7r : (-345778247/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2072539527/2500000000) := cos_encl2 _ (3791/1024) (isub (-345778247/400000000) (-2072539527/2500000000) (imul_py (-1693919511/2000000000) (-1058127091/1250000000) pt42.1 hd7.1 (by norm_num)) (imul_nx (-8742931/500000000) (8742931/500000000) pt42.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-5595129763/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-40281079/80000000) := sin_encl2 _ (3791/1024) (iadd (-5595129763/10000000000) (-40281079/80000000) (imul_py (-5316570067/10000000000) (-5313694571/10000000000) pt42.2 hd7.1 (by norm_num)) (imul_nx (-17409981/625000000) (17409981/625000000) pt42.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-345778247/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2072539527/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-5595129763/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-40281079/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1633649279/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1387282803/5000000000) := imul_px (-1633649279/5000000000) (-1387282803/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-132172567/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-421292087/2500000000) := imul_px (-132172567/625000000) (-421292087/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (-2172831393/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (-4996093/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-3438093599/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-2172897233/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp46 rp47 h1 h2
  have hx8r : (118189218904403696137/3840000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (3553765594732362443/115200000000000000) := imul_nn (118189218904403696137/3840000000000000000) (3553765594732362443/115200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5919635/1048576) (5993581/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5817/1024) (36973/1048576) (by norm_num) hx8
  have hc8r : (1606829/2000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8438921069/10000000000) := cos_encl2 _ (5817/1024) (isub (1606829/2000000) (8438921069/10000000000) (imul_nn (1646794431/2000000000) (4119546957/5000000000) pt45.1 hd8.1 (by norm_num)) (imul_nx (-39965431/2000000000) (39965431/2000000000) pt45.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-14894319/25000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2686590209/5000000000) := sin_encl2 _ (5817/1024) (iadd (-14894319/25000000) (-2686590209/5000000000) (imul_py (-708401937/1250000000) (-2831846261/5000000000) pt45.2 hd8.1 (by norm_num)) (imul_px (-36314013/1250000000) (36314013/1250000000) pt45.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1606829/2000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (8438921069/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-14894319/25000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2686590209/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (311789423/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (745902591/2500000000) := imul_nn (311789423/1250000000) (745902591/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-421275129/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-834090409/5000000000) := imul_px (-421275129/2000000000) (-834090409/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (321483991/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2978614271/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-8982562843/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1503493821/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp49 rp50 h1 h2
  have hx9r : (31220913325501384177/960000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (3755056802669122699/115200000000000000) := imul_nn (31220913325501384177/960000000000000000) (3755056802669122699/115200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (289893/262144) (309403/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2341/2048) (9755/262144) (by norm_num) hx9
  have hc9r : (3806592023/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1121665513/2500000000) := cos_encl2 _ (2341/2048) (isub (3806592023/10000000000) (1121665513/2500000000) (imul_nn (2072595509/5000000000) (4148063057/10000000000) pt48.1 hd9.1 (by norm_num)) (imul_px (-67719799/2000000000) (67719799/2000000000) pt48.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (1787687613/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1156682079/1250000000) := sin_encl2 _ (2341/2048) (iadd (1787687613/2000000000) (1156682079/1250000000) (imul_nn (909279733/1000000000) (9099097367/10000000000) pt48.2 hd9.1 (by norm_num)) (imul_px (-30871853/2000000000) (30871853/2000000000) pt48.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3806592023/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1121665513/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (1787687613/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1156682079/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (553024879/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1495554731/10000000000) := imul_nn (553024879/5000000000) (1495554731/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (519433509/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (616897403/2000000000) := imul_nn (519433509/2000000000) (616897403/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (1427533749/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2237084501/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-3192697649/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2929488269/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp52 rp53 h1 h2
  have hx10r : (13087202893044939307/384000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (655852987321391507/19200000000000000) := imul_nn (13087202893044939307/384000000000000000) (655852987321391507/19200000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (2794573/1048576) (2876339/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (2769/1024) (40883/1048576) (by norm_num) hx10
  have hc10r : (-9223358853/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8886105423/10000000000) := cos_encl2 _ (2769/1024) (isub (-9223358853/10000000000) (-8886105423/10000000000) (imul_py (-9058174579/10000000000) (-9051289697/10000000000) pt51.1 hd10.1 (by norm_num)) (imul_px (-82592137/5000000000) (82592137/5000000000) pt51.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (776058381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4589851651/10000000000) := sin_encl2 _ (2769/1024) (iadd (776058381/2000000000) (4589851651/10000000000) (imul_nn (2116730841/5000000000) (2118340937/5000000000) pt51.2 hd10.1 (by norm_num)) (imul_nx (-353169777/10000000000) (353169777/10000000000) pt51.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-9223358853/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8886105423/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (776058381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4589851651/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-2916683521/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-152086693/625000000) := imul_px (-2916683521/10000000000) (-152086693/625000000) hp10 hc10 (by norm_num)
  have hi10 : (1062586113/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1451439209/10000000000) := imul_nn (1062586113/10000000000) (1451439209/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-372287443/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1020390957/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-1064561837/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-73902453/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp55 rp56 h1 h2
  have hx11r : (68144586809993878129/1920000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (455333669023771163/12800000000000000) := imul_nn (68144586809993878129/1920000000000000000) (455333669023771163/12800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (534255/131072) (544913/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (8431/2048) (5329/131072) (by norm_num) hx11
  have hc11r : (-594734189/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5269617721/10000000000) := cos_encl2 _ (8431/2048) (isub (-594734189/1000000000) (-5269617721/10000000000) (imul_py (-2805399231/5000000000) (-5606161149/10000000000) pt54.1 hd11.1 (by norm_num)) (imul_nx (-84135857/2500000000) (84135857/2500000000) pt54.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-4252867661/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1005332117/1250000000) := sin_encl2 _ (8431/2048) (iadd (-4252867661/5000000000) (-1005332117/1250000000) (imul_py (-1655523369/2000000000) (-8270775413/10000000000) pt54.2 hd11.1 (by norm_num)) (imul_nx (-228118477/10000000000) (228118477/10000000000) pt54.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-594734189/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5269617721/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-4252867661/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1005332117/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-56037243/312500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1367714701/10000000000) := imul_px (-56037243/312500000) (-1367714701/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-2564576731/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-1043724679/5000000000) := imul_px (-2564576731/10000000000) (-1043724679/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-820585387/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (673067213/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1971846479/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1782749209/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp58 rp59 h1 h2
  have hx12r : (141234639253947299731/3840000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (4246705464489218137/115200000000000000) := imul_nn (141234639253947299731/3840000000000000000) (4246705464489218137/115200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2812113/524288) (2856239/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (11071/2048) (22063/524288) (by norm_num) hx12
  have hc12r : (6062039349/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6714996851/10000000000) := cos_encl2 _ (11071/2048) (isub (6062039349/10000000000) (6714996851/10000000000) (imul_nn (6385688521/10000000000) (6391347679/10000000000) pt57.1 hd12.1 (by norm_num)) (imul_nx (-80912293/2500000000) (80912293/2500000000) pt57.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-497494201/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7415178089/10000000000) := sin_encl2 _ (11071/2048) (iadd (-497494201/625000000) (-7415178089/10000000000) (imul_py (-7690947591/10000000000) (-3842068857/5000000000) pt57.2 hd12.1 (by norm_num)) (imul_px (-2151677/80000000) (2151677/80000000) pt57.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (6062039349/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (6714996851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-497494201/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-7415178089/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (374557991/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (969226893/5000000000) := imul_nn (374557991/2500000000) (969226893/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-229782867/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1832659967/10000000000) := imul_px (-229782867/1000000000) (-1832659967/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-111506849/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2611520999/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-5092607293/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1079631677/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp61 rp62 h1 h2
  have hx13r : (48594675543329355121/1280000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (438349845190329287/11520000000000000) := imul_nn (48594675543329355121/1280000000000000000) (438349845190329287/11520000000000000) hT hL13 (by norm_num)
  have hx13 := ared 6 (138983/524288) (184601/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (79/256) (22809/524288) (by norm_num) hx13
  have hc13r : (9386467761/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1931949661/2000000000) := cos_encl2 _ (79/256) (isub (9386467761/10000000000) (1931949661/2000000000) (imul_nn (9518599897/10000000000) (9527616169/10000000000) pt60.1 hd13.1 (by norm_num)) (imul_px (-16516517/1250000000) (16516517/1250000000) pt60.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (2619820749/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (862921847/2500000000) := sin_encl2 _ (79/256) (iadd (2619820749/10000000000) (862921847/2500000000) (imul_nn (121372679/400000000) (1518595581/5000000000) pt60.2 hd13.1 (by norm_num)) (imul_px (-207248113/5000000000) (207248113/5000000000) pt60.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (9386467761/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (1931949661/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (2619820749/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (862921847/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (443546153/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (1339566789/5000000000) := imul_nn (443546153/2000000000) (1339566789/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (123796453/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (19146527/200000000) := imul_nn (123796453/2000000000) (19146527/200000000) hp13 hs13 (by norm_num)
  have hS13 : (433621181/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (5290654577/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-9566232321/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-888166407/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp64 rp65 h1 h2
  have hx14r : (1874951268041113823/48000000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (563768622039250471/14400000000000000) := imul_nn (1874951268041113823/48000000000000000) (563768622039250471/14400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 6 (1428141/1048576) (1522003/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2881/2048) (46931/1048576) (by norm_num) hx14
  have hc14r : (1190035919/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1037395097/5000000000) := cos_encl2 _ (2881/2048) (isub (1190035919/10000000000) (1037395097/5000000000) (imul_nn (815797571/5000000000) (1633230971/10000000000) pt63.1 hd14.1 (by norm_num)) (imul_px (-441559223/10000000000) (441559223/10000000000) pt63.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (2445686653/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4969412349/5000000000) := sin_encl2 _ (2881/2048) (iadd (2445686653/2500000000) (4969412349/5000000000) (imul_nn (197116899/200000000) (246643159/250000000) pt63.2 hd14.1 (by norm_num)) (imul_px (-36549169/5000000000) (36549169/5000000000) pt63.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1190035919/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1037395097/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (2445686653/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (4969412349/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (33711091/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (554511303/10000000000) := imul_nn (33711091/1250000000) (554511303/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (1108494479/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (20752063/78125000) := imul_nn (1108494479/5000000000) (20752063/78125000) hp14 hs14 (by norm_num)
  have hS14 : (703309909/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (146129147/250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-7349243363/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1784567971/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-146129147/500000000) (-61539617/2000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-21805307131/2000000000) (-26413929627/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (235977637/625000000) (3881579121/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-108173476403/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (-1895846947/1000000000) := iadd (-108173476403/10000000000) (-1895846947/1000000000) (iadd (-22389823719/2000000000) (-417525433/156250000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10409902421/10000000000) (17342688349/2000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (780748487/10000000000) (1837310841/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (7759461353/2500000000) (145264441/39062500) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (-30452416157/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (27447423923/5000000000) := isub (-30452416157/10000000000) (27447423923/5000000000) (isub (6735280739/10000000000) (42966346629/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-69313913/2500000000) (-58994409/5000000000) hM hr14 (by norm_num)
  have u2 := imul_nn (16407161641/5000000000) (39405861853/10000000000) hT hi14 (by norm_num)
  have hY := iadd (3253706763/1000000000) (7857574607/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3991744331/10000000000) (1028276711/1250000000) hT hr14 (by norm_num)
  have v2 := imul_py (-20752063/156250000) (-969932669/10000000000) hM hi14 (by norm_num)
  have hYI := isub (4961677/10000000) (238858643/250000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-440721070843/2000000000) (-109648646681/500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (9271918403/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-122192407627/10000000000) (-591420081/100000000) hw hr14 (by norm_num)
  have g2 := imul_nn (0) (1231433183/2500000000) hwi hi14 (by norm_num)
  have hZ := iadd (-122192407627/10000000000) (-6777034421/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (1028276711/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_py (-146333942841/2500000000) (-243089838951/5000000000) hw hi14 (by norm_num)
  have hZI := isub (243089838951/5000000000) (23454561923/400000000) g3 g4 (by norm_num)
  have hPR2 : (-128544748681/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (-35549719209/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-32335662363/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (55904271537/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (35549719209/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_neg (d := (35549719209/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 14 σ t (1/2) (9/16) (8545/576) (2241951/8388608) (35549719209/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (85061/5760) ≤ t) (h4 : t ≤ (56837/3840)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (85061/5760) ≤ t ∧ t ≤ (56837/3840) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp66 rp67 h1 h2
  have hx2r : (3275544018085016103/320000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19698203150768061029/1920000000000000000) := imul_nn (3275544018085016103/320000000000000000) (19698203150768061029/1920000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2072203/524288) (2084725/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (8119/2048) (6261/524288) (by norm_num) hx2
  have hc2r : (-861190423/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-671396331/1000000000) := cos_encl2 _ (8119/2048) (isub (-861190423/1250000000) (-671396331/1000000000) (imul_py (-3400992927/5000000000) (-170037521/250000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-8753753/1000000000) (8753753/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-3705753791/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3624263747/5000000000) := sin_encl2 _ (8119/2048) (iadd (-3705753791/5000000000) (-3624263747/5000000000) (imul_py (-45814243/62500000) (-1832439049/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-40614351/5000000000) (40614351/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-861190423/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-671396331/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-3705753791/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3624263747/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2332544243/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-544183191/1250000000) := imul_px (-2332544243/5000000000) (-544183191/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-5018538549/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4700087433/10000000000) := imul_px (-5018538549/10000000000) (-4700087433/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2667455757/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (705816809/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5018538549/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4700087433/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp68 rp69 h1 h2
  have hx3r : (46724529943159413929/2880000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62441826651079896163/3840000000000000000) := imul_nn (46724529943159413929/2880000000000000000) (62441826651079896163/3840000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1917341/524288) (1936995/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (941/256) (9827/524288) (by norm_num) hx3
  have hc3r : (-1740450319/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-850987719/1000000000) := cos_encl2 _ (941/256) (isub (-1740450319/2000000000) (-850987719/1000000000) (imul_py (-8606820329/10000000000) (-1075663557/1250000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-47715633/5000000000) (47715633/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2626375267/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-123230301/250000000) := sin_encl2 _ (941/256) (iadd (-2626375267/5000000000) (-123230301/250000000) (imul_py (-5091428467/10000000000) (-5090534107/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-161322067/10000000000) (161322067/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1740450319/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-850987719/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2626375267/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-123230301/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1172711209/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2141373183/5000000000) := imul_px (-1172711209/2500000000) (-2141373183/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2831432469/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2480713233/10000000000) := imul_px (-2831432469/10000000000) (-2480713233/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (322033339/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (681894053/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-3924985509/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-3590400333/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp70 rp71 h1 h2
  have hx4r : (19653264108523281073/960000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3939640630151088643/192000000000000000) := imul_nn (19653264108523281073/960000000000000000) (3939640630151088643/192000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1701401/1048576) (1750503/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3371/2048) (24551/1048576) (by norm_num) hx4
  have hc4r : (-61547749/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-51760831/1000000000) := cos_encl2 _ (3371/2048) (isub (-61547749/625000000) (-51760831/1000000000) (imul_py (-93911139/1250000000) (-375541591/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-29184359/1250000000) (29184359/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9951414619/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (399573149/400000000) := sin_encl2 _ (3371/2048) (iadd (9951414619/10000000000) (399573149/400000000) (imul_nn (4984502523/5000000000) (4985869149/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-17590427/10000000000) (17590427/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-61547749/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-51760831/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9951414619/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (399573149/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-451516427/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-54406853/2500000000) := imul_px (-451516427/10000000000) (-54406853/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2092026509/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1145032233/2500000000) := imul_nn (2092026509/5000000000) (1145032233/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (192550251/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (573080347/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1832959/5000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1300335867/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp72 rp73 h1 h2
  have hx5r : (45633466089825872729/1920000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9147562262906752663/384000000000000000) := imul_nn (45633466089825872729/1920000000000000000) (9147562262906752663/384000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1289073/262144) (1303439/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (10127/2048) (7183/262144) (by norm_num) hx5
  have hc5r : (2035973681/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (642530169/2500000000) := cos_encl2 _ (10127/2048) (isub (2035973681/10000000000) (642530169/2500000000) (imul_nn (2302614807/10000000000) (46069591/200000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-133320563/5000000000) (133320563/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1958840173/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9664312599/10000000000) := sin_encl2 _ (10127/2048) (iadd (-1958840173/2000000000) (-9664312599/10000000000) (imul_py (-9731083289/10000000000) (-389097207/400000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-7889697/1250000000) (7889697/1250000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (2035973681/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (642530169/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1958840173/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9664312599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (46536719/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (207880149/2000000000) := imul_nn (46536719/625000000) (207880149/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-3960942287/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1767195339/5000000000) := imul_px (-3960942287/10000000000) (-1767195339/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (187427551/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2185561439/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7626860287/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1533765603/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp74 rp75 h1 h2
  have hx6r : (152408852211928139381/5760000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20367646590513109393/768000000000000000) := imul_nn (152408852211928139381/5760000000000000000) (20367646590513109393/768000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (173949/131072) (181891/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (695/512) (3971/131072) (by norm_num) hx6
  have hc6r : (910262893/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2413682879/10000000000) := cos_encl2 _ (695/512) (isub (910262893/5000000000) (2413682879/10000000000) (imul_nn (423323683/2000000000) (8470361/40000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-296092629/10000000000) (296092629/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9704578633/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4918687151/5000000000) := sin_encl2 _ (695/512) (iadd (9704578633/10000000000) (4918687151/5000000000) (imul_nn (9768733837/10000000000) (4886609549/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-16038801/2500000000) (16038801/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (910262893/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2413682879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9704578633/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4918687151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (594089803/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (110123583/1250000000) := imul_nn (594089803/10000000000) (110123583/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (3166882479/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3590618847/10000000000) := imul_nn (3166882479/10000000000) (3590618847/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (765613779/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3066550103/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-278748613/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-508888713/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp76 rp77 h1 h2
  have hx7r : (165521063188714532119/5760000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (9216641261825622229/320000000000000000) := imul_nn (165521063188714532119/5760000000000000000) (9216641261825622229/320000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3778221/1048576) (3847507/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (7447/2048) (34643/1048576) (by norm_num) hx7
  have hc7r : (-8958243327/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-34559069/40000000) := cos_encl2 _ (7447/2048) (isub (-8958243327/10000000000) (-34559069/40000000) (imul_py (-4400703507/5000000000) (-8796603563/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-156836313/10000000000) (156836313/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-6297389/12500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-890751237/2000000000) := sin_encl2 _ (7447/2048) (iadd (-6297389/12500000) (-890751237/2000000000) (imul_py (-18543473/39062500) (-4744538297/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-9086941/312500000) (9086941/312500000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-8958243327/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-34559069/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-6297389/12500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-890751237/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1499082143/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2560445511/10000000000) := imul_px (-1499082143/5000000000) (-2560445511/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-421524759/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1319896671/10000000000) := imul_px (-421524759/2500000000) (-1319896671/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (-183367091/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (31631537/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1536519211/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-966085059/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp78 rp79 h1 h2
  have hx8r : (176879376976748997961/5760000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118189218904507480499/3840000000000000000) := imul_nn (176879376976748997961/5760000000000000000) (118189218904507480499/3840000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5845807/1048576) (5919953/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5745/1024) (37073/1048576) (by norm_num) hx8
  have hc8r : (3797681291/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2010231399/2500000000) := cos_encl2 _ (5745/1024) (isub (3797681291/5000000000) (2010231399/2500000000) (imul_nn (7815700123/10000000000) (1564117611/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-220337541/10000000000) (220337541/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3254273873/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5951649999/10000000000) := sin_encl2 _ (5745/1024) (iadd (-3254273873/5000000000) (-5951649999/10000000000) (imul_py (-6232046413/10000000000) (-1557037833/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-276501333/10000000000) (276501333/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (3797681291/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2010231399/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3254273873/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5951649999/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2070699073/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (499284583/2000000000) := imul_nn (2070699073/10000000000) (499284583/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2020673807/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1622579041/10000000000) := imul_px (-2020673807/10000000000) (-1622579041/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (120752469/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3002527507/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-8166750651/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-5486919277/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp80 rp81 h1 h2
  have hx9r : (46724529943179148081/1440000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124883653302109377907/3840000000000000000) := imul_nn (46724529943179148081/1440000000000000000) (124883653302109377907/3840000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (540887/524288) (579881/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (2189/2048) (19497/524288) (by norm_num) hx9
  have hc9r : (280126061/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (513735111/1000000000) := cos_encl2 _ (2189/2048) (isub (280126061/625000000) (513735111/1000000000) (imul_nn (240401031/500000000) (2405673733/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-81500911/2500000000) (81500911/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (536342659/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (894538889/1000000000) := sin_encl2 _ (2189/2048) (iadd (536342659/625000000) (894538889/1000000000) (imul_nn (1752080979/2000000000) (8766466539/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-178922351/10000000000) (178922351/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (280126061/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (513735111/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (536342659/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (894538889/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (567599121/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (9329493/62500000) := imul_nn (567599121/5000000000) (9329493/62500000) hp9 hc9 (by norm_num)
  have hi9 : (1086752231/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (519837971/2000000000) := imul_nn (1086752231/5000000000) (519837971/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (1738960587/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4495246387/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5993246189/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1443864711/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp82 rp83 h1 h2
  have hx10r : (19586019059508692971/576000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (21812004821758881851/640000000000000000) := imul_nn (19586019059508692971/576000000000000000) (21812004821758881851/640000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (2713269/1048576) (2794827/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (5379/2048) (40779/1048576) (by norm_num) hx10
  have hc10r : (-8893887137/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8504127371/10000000000) := cos_encl2 _ (5379/2048) (isub (-8893887137/10000000000) (-8504127371/10000000000) (imul_py (-2175574411/2500000000) (-8491911/9765625) pt24.1 hd10.1 (by norm_num)) (imul_px (-191589493/10000000000) (191589493/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4584303967/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (42119137/80000000) := sin_encl2 _ (5379/2048) (iadd (4584303967/10000000000) (42119137/80000000) (imul_nn (2461367661/5000000000) (492646077/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-67686271/2000000000) (67686271/2000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-8893887137/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8504127371/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4584303967/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (42119137/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-2435520699/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-100832247/500000000) := imul_px (-2435520699/10000000000) (-100832247/500000000) hp10 hc10 (by norm_num)
  have hi10 : (1087108999/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1441749097/10000000000) := imul_nn (1087108999/10000000000) (1441749097/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-43535007/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2478601447/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-490613719/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-57839213/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp85 rp86 h1 h2
  have hx11r : (101983684899711266737/2880000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (45429724540030570377/1280000000000000000) := imul_nn (101983684899711266737/2880000000000000000) (45429724540030570377/1280000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (261821/65536) (267139/65536) hx11r (by norm_num)
  have hd11 := dtrig _ (8265/2048) (2659/65536) (by norm_num) hx11
  have hc11r : (-102795267/156250000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5941113623/10000000000) := cos_encl2 _ (8265/2048) (isub (-102795267/156250000) (-5941113623/10000000000) (imul_py (-195705709/312500000) (-6257428023/10000000000) pt84.1 hd11.1 (by norm_num)) (imul_nx (-395393/12500000) (395393/12500000) pt84.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-8050249143/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-753564717/1000000000) := sin_encl2 _ (8265/2048) (iadd (-8050249143/10000000000) (-753564717/1000000000) (imul_py (-7796156623/10000000000) (-778973969/1000000000) pt84.2 hd11.1 (by norm_num)) (imul_nx (-6352313/250000000) (6352313/250000000) pt84.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-102795267/156250000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5941113623/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-8050249143/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-753564717/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-3415073/20000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1327385703/10000000000) := imul_px (-3415073/20000000) (-1327385703/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-1044711147/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-841821159/5000000000) := imul_px (-1044711147/5000000000) (-841821159/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-601024153/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (8993873/78125000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1748889871/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-3129622643/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_nx (-62957111/1250000000) (262948067/2500000000) hM hS11 (by norm_num)
  have e2 := imul_px (-20708677833/2000000000) (-46216811047/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-37565803/20000000) (-14601242733/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-122829947553/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-7470782689/1250000000) := iadd (-122829947553/10000000000) (-7470782689/1250000000) (iadd (-104047046053/10000000000) (-45165018779/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-555996253/156250000) (17039491991/10000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (1173608491/10000000000) (122422291/400000000) hM hI11 (by norm_num)
  have f3 := icmul (-11491822617/5000000000) (-9260032749/5000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (-20124251969/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (19424764367/5000000000) := isub (-20124251969/10000000000) (19424764367/5000000000) (isub (-38644317467/10000000000) (31731767/20000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (248884819/5000000000) (747047219/10000000000) hM hr11 (by norm_num)
  have u2 := imul_px (-15463085277/5000000000) (-2486324639/1000000000) hT hi11 (by norm_num)
  have hY := iadd (-7607100229/2500000000) (-24116199171/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5054752711/2000000000) (-9801107229/5000000000) hT hr11 (by norm_num)
  have v2 := imul_nx (631365869/10000000000) (457061127/5000000000) hM hi11 (by norm_num)
  have hYI := isub (-26187885809/10000000000) (-20233580327/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2193519808621/10000000000) (-27286377409/125000000) hm hsq (by norm_num)
  have hwi := imul_nn (9229709201/5000000000) (37003255209/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (144878189037/5000000000) (37455151367/1000000000) hw hr11 (by norm_num)
  have g2 := imul_px (-7731542639/10000000000) (-1553952899/5000000000) hwi hi11 (by norm_num)
  have hZ := iadd (56404967087/2000000000) (5803806373/156250000) g1 g2 (by norm_num)
  have g3 := imul_px (-6318440889/10000000000) (-2450276807/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_nx (73504799537/2000000000) (458318919047/10000000000) hw hi11 (by norm_num)
  have hZI := isub (-7259958749/156250000) (-92493568623/2500000000) g3 g4 (by norm_num)
  have hPR2 : (-21727059237/2000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-41738094327/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-6763720903/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (49140636227/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (41738094327/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (41738094327/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 11 σ t (9/16) (5/8) (56837/3840) (4354485/16777216) (41738094327/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (56837/3840) ≤ t) (h4 : t ≤ (8545/576)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56837/3840) ≤ t ∧ t ≤ (8545/576) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp66 rp67 h1 h2
  have hx2r : (6566067716905446453/640000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (592294265789232653/57600000000000000) := imul_nn (6566067716905446453/640000000000000000) (592294265789232653/57600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4169015/1048576) (4193993/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8167/2048) (12489/1048576) (by norm_num) hx2
  have hc2r : (-13435023/20000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3269339213/5000000000) := cos_encl2 _ (8167/2048) (isub (-13435023/20000000) (-3269339213/5000000000) (imul_py (-1325666007/2000000000) (-6627859891/10000000000) pt27.1 hd2.1 (by norm_num)) (imul_nx (-17836293/2000000000) (17836293/2000000000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7566618917/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-463012199/625000000) := sin_encl2 _ (8167/2048) (iadd (-7566618917/10000000000) (-463012199/625000000) (imul_py (-7487672599/10000000000) (-3743570751/5000000000) pt27.2 hd2.1 (by norm_num)) (imul_nx (-39473159/5000000000) (39473159/5000000000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-13435023/20000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3269339213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7566618917/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-463012199/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4548614441/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4239807371/10000000000) := imul_px (-4548614441/10000000000) (-4239807371/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-5123568761/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-960723819/2000000000) := imul_px (-5123568761/10000000000) (-960723819/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (5451385559/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5760192629/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5123568761/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-960723819/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp68 rp69 h1 h2
  have hx3r : (31220913325488197993/1920000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1877528401335319291/115200000000000000) := imul_nn (31220913325488197993/1920000000000000000) (1877528401335319291/115200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (3873607/1048576) (3912889/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1901/512) (19641/1048576) (by norm_num) hx3
  have hc3r : (-4256641053/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4154619491/5000000000) := cos_encl2 _ (1901/512) (isub (-4256641053/5000000000) (-4154619491/5000000000) (imul_py (-1051499799/1250000000) (-1051315337/1250000000) pt30.1 hd3.1 (by norm_num)) (imul_nx (-50641857/5000000000) (50641857/5000000000) pt30.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2782404851/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-164022777/312500000) := sin_encl2 _ (1901/512) (iadd (-2782404851/5000000000) (-164022777/312500000) (imul_py (-5407243573/10000000000) (-5406294993/10000000000) pt30.2 hd3.1 (by norm_num)) (imul_nx (-157566129/10000000000) (157566129/10000000000) pt30.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4256641053/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4154619491/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2782404851/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-164022777/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4588983089/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1045442909/2500000000) := imul_px (-4588983089/10000000000) (-1045442909/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-1499822119/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2641515731/10000000000) := imul_px (-1499822119/5000000000) (-2641515731/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (86240247/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1578420993/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-8123212999/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-3722567413/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp70 rp71 h1 h2
  have hx4r : (13132135433819702641/640000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (118458853157770651/5760000000000000) := imul_nn (13132135433819702641/640000000000000000) (118458853157770651/5760000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (54703/32768) (56241/32768) hx4r (by norm_num)
  have hd4 := dtrig _ (3467/2048) (769/32768) (by norm_num) hx4
  have hc4r : (-90665729/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-984448903/10000000000) := cos_encl2 _ (3467/2048) (isub (-90665729/625000000) (-984448903/10000000000) (imul_py (-304429487/2500000000) (-1217382619/10000000000) pt33.1 hd4.1 (by norm_num)) (imul_px (-58233429/2500000000) (58233429/2500000000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1236783821/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (995415867/1000000000) := sin_encl2 _ (3467/2048) (iadd (1236783821/1250000000) (995415867/1000000000) (imul_nn (1984569599/2000000000) (9925581243/10000000000) pt33.2 hd4.1 (by norm_num)) (imul_nx (-28577427/10000000000) (28577427/10000000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-90665729/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-984448903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1236783821/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (995415867/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-665126941/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-103477409/2500000000) := imul_px (-665126941/10000000000) (-103477409/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (130000841/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (912800677/2000000000) := imul_nn (130000841/312500000) (912800677/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (197275529/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1164511357/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3963186087/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2881131441/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp72 rp73 h1 h2
  have hx5r : (30491874209654637593/1280000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (275052939235139791/11520000000000000) := imul_nn (30491874209654637593/1280000000000000000) (275052939235139791/11520000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (5213749/1048576) (5270987/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (10239/2048) (28619/1048576) (by norm_num) hx5
  have hc5r : (2569125543/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3093698213/10000000000) := cos_encl2 _ (10239/2048) (isub (2569125543/10000000000) (3093698213/10000000000) (imul_nn (1415442243/5000000000) (283193927/1000000000) pt36.1 hd5.1 (by norm_num)) (imul_nx (-261758943/10000000000) (261758943/10000000000) pt36.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9667919373/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9509761851/10000000000) := sin_encl2 _ (10239/2048) (iadd (-9667919373/10000000000) (-9509761851/10000000000) (imul_py (-9590626673/10000000000) (-9587054551/10000000000) pt36.2 hd5.1 (by norm_num)) (imul_px (-772927/100000000) (772927/100000000) pt36.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (2569125543/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3093698213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9667919373/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9509761851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (939569501/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1251144453/10000000000) := imul_nn (939569501/10000000000) (1251144453/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-3909871893/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-695573809/2000000000) := imul_px (-3909871893/10000000000) (-695573809/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (113684503/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (241565581/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-393652899/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3179500243/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp74 rp75 h1 h2
  have hx6r : (101838232952461876277/3840000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (612423386582453401/23040000000000000) := imul_nn (101838232952461876277/3840000000000000000) (612423386582453401/23040000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (727517/524288) (759331/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (363/256) (15907/524288) (by norm_num) hx6
  have hc6r : (122176723/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (911099623/5000000000) := cos_encl2 _ (363/256) (isub (122176723/1000000000) (911099623/5000000000) (imul_nn (15216329/100000000) (190291697/1250000000) pt39.1 hd6.1 (by norm_num)) (imul_px (-29986567/1000000000) (29986567/1000000000) pt39.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9832708889/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4964816839/5000000000) := sin_encl2 _ (363/256) (iadd (9832708889/10000000000) (4964816839/5000000000) (imul_nn (9878896787/10000000000) (494172289/500000000) pt39.2 hd6.1 (by norm_num)) (imul_px (-23093949/5000000000) (23093949/5000000000) pt39.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (122176723/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (911099623/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9832708889/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4964816839/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (79739541/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (665098507/10000000000) := imul_nn (79739541/2000000000) (665098507/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1604347529/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (724858661/2000000000) := imul_nn (1604347529/5000000000) (724858661/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (307108547/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3080754317/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2332181461/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2734707181/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp76 rp77 h1 h2
  have hx7r : (110599695141803739223/3840000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (277130037061421053/9600000000000000) := imul_nn (110599695141803739223/3840000000000000000) (277130037061421053/9600000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3847497/1048576) (3916471/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3791/1024) (34487/1048576) (by norm_num) hx7
  have hc7r : (-345778247/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2072539527/2500000000) := cos_encl2 _ (3791/1024) (isub (-345778247/400000000) (-2072539527/2500000000) (imul_py (-1693919511/2000000000) (-1058127091/1250000000) pt42.1 hd7.1 (by norm_num)) (imul_nx (-8742931/500000000) (8742931/500000000) pt42.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-5595129763/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-40281079/80000000) := sin_encl2 _ (3791/1024) (iadd (-5595129763/10000000000) (-40281079/80000000) (imul_py (-5316570067/10000000000) (-5313694571/10000000000) pt42.2 hd7.1 (by norm_num)) (imul_nx (-17409981/625000000) (17409981/625000000) pt42.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-345778247/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2072539527/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-5595129763/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-40281079/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1446572661/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2456836799/10000000000) := imul_px (-1446572661/5000000000) (-2456836799/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-234073769/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1492191643/10000000000) := imul_px (-234073769/1250000000) (-1492191643/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (-1357602587/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (311958759/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-3268476537/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-528362353/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp78 rp79 h1 h2
  have hx8r : (118189218904403696137/3840000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (3553765594732362443/115200000000000000) := imul_nn (118189218904403696137/3840000000000000000) (3553765594732362443/115200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5919635/1048576) (5993581/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5817/1024) (36973/1048576) (by norm_num) hx8
  have hc8r : (1606829/2000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8438921069/10000000000) := cos_encl2 _ (5817/1024) (isub (1606829/2000000) (8438921069/10000000000) (imul_nn (1646794431/2000000000) (4119546957/5000000000) pt45.1 hd8.1 (by norm_num)) (imul_nx (-39965431/2000000000) (39965431/2000000000) pt45.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-14894319/25000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2686590209/5000000000) := sin_encl2 _ (5817/1024) (iadd (-14894319/25000000) (-2686590209/5000000000) (imul_py (-708401937/1250000000) (-2831846261/5000000000) pt45.2 hd8.1 (by norm_num)) (imul_px (-36314013/1250000000) (36314013/1250000000) pt45.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1606829/2000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (8438921069/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-14894319/25000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2686590209/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2190322901/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (654996607/2500000000) := imul_nn (2190322901/10000000000) (654996607/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1849663639/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-292974551/2000000000) := imul_px (-1849663639/10000000000) (-292974551/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (416360157/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1621951973/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-8386616713/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-5691771579/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp80 rp81 h1 h2
  have hx9r : (31220913325501384177/960000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (3755056802669122699/115200000000000000) := imul_nn (31220913325501384177/960000000000000000) (3755056802669122699/115200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (289893/262144) (309403/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2341/2048) (9755/262144) (by norm_num) hx9
  have hc9r : (3806592023/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1121665513/2500000000) := cos_encl2 _ (2341/2048) (isub (3806592023/10000000000) (1121665513/2500000000) (imul_nn (2072595509/5000000000) (4148063057/10000000000) pt48.1 hd9.1 (by norm_num)) (imul_px (-67719799/2000000000) (67719799/2000000000) pt48.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (1787687613/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1156682079/1250000000) := sin_encl2 _ (2341/2048) (iadd (1787687613/2000000000) (1156682079/1250000000) (imul_nn (909279733/1000000000) (9099097367/10000000000) pt48.2 hd9.1 (by norm_num)) (imul_px (-30871853/2000000000) (30871853/2000000000) pt48.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3806592023/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1121665513/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (1787687613/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1156682079/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (964127667/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1303653383/10000000000) := imul_nn (964127667/10000000000) (1303653383/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2263913597/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1344351313/5000000000) := imul_nn (2263913597/10000000000) (1344351313/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1796847981/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4547557329/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1530675779/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3003068953/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp82 rp83 h1 h2
  have hx10r : (13087202893044939307/384000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (655852987321391507/19200000000000000) := imul_nn (13087202893044939307/384000000000000000) (655852987321391507/19200000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (2794573/1048576) (2876339/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (2769/1024) (40883/1048576) (by norm_num) hx10
  have hc10r : (-9223358853/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8886105423/10000000000) := cos_encl2 _ (2769/1024) (isub (-9223358853/10000000000) (-8886105423/10000000000) (imul_py (-9058174579/10000000000) (-9051289697/10000000000) pt51.1 hd10.1 (by norm_num)) (imul_px (-82592137/5000000000) (82592137/5000000000) pt51.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (776058381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4589851651/10000000000) := sin_encl2 _ (2769/1024) (iadd (776058381/2000000000) (4589851651/10000000000) (imul_nn (2116730841/5000000000) (2118340937/5000000000) pt51.2 hd10.1 (by norm_num)) (imul_nx (-353169777/10000000000) (353169777/10000000000) pt51.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-9223358853/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8886105423/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (776058381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4589851651/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-631435981/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-421445229/2000000000) := imul_px (-631435981/2500000000) (-421445229/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (920161551/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (628447299/5000000000) := imul_nn (920161551/10000000000) (628447299/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (-728895943/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (152520699/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-1040508313/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-349234871/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_nx (-1067644893/10000000000) (39861497/1250000000) hM hS10 (by norm_num)
  have e2 := imul_px (-15436013081/2000000000) (-12922827059/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (-631435981/250000000) (-421445229/200000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-51752574769/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (-5824877949/1250000000) := iadd (-51752574769/5000000000) (-5824877949/1250000000) (iadd (-39123855149/5000000000) (-12763381071/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-10813221933/10000000000) (36202482583/10000000000) hT hS10 (by norm_num)
  have f2 := imul_nx (654815383/10000000000) (455222387/2000000000) hM hI10 (by norm_num)
  have f3 := icmul (920161551/1000000000) (628447299/500000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (-3207284981/1250000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (2634605169/1000000000) := isub (-3207284981/1250000000) (2634605169/1000000000) (isub (-3272333467/2500000000) (5554323/1562500) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (197552451/2500000000) (1105012967/10000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (13619589081/10000000000) (9323059323/5000000000) hT hi10 (by norm_num)
  have hY := iadd (2881959777/2000000000) (19751131613/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2341849157/625000000) (-3118969073/1000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-549891387/10000000000) (-345060581/10000000000) hM hi10 (by norm_num)
  have hYI := isub (-37124525931/10000000000) (-30639799343/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-440705445843/2000000000) (-109644740431/500000000) hm hsq (by norm_num)
  have hwi := imul_nn (4625406901/2500000000) (9271918403/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (92418505479/2000000000) (34784659441/625000000) hw hr10 (by norm_num)
  have g2 := imul_nn (340489727/2000000000) (2330764831/5000000000) hwi hi10 (by norm_num)
  have hZ := iadd (46379497603/1000000000) (280608040359/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-9367396629/10000000000) (-3898711341/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-55392029419/2000000000) (-201781748827/10000000000) hw hi10 (by norm_num)
  have hZI := isub (96207176099/5000000000) (136530717877/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-27378939303/2500000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (-49127122361/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-8734927243/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (47183826621/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (49127122361/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_neg (d := (49127122361/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 10 σ t (9/16) (5/8) (8545/576) (1148577/4194304) (49127122361/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (147/10) ≤ t) (h4 : t ≤ (169733/11520)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/10) ≤ t ∧ t ≤ (169733/11520) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp88 rp89 h1 h2
  have hx2r : (50946317771087529/5000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (58824975199066018661/5760000000000000000) := imul_nn (50946317771087529/5000000000000000) (58824975199066018661/5760000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4095819/1048576) (4120757/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1003/256) (12469/1048576) (by norm_num) hx2
  have hc2r : (-902237179/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-88134347/125000000) := cos_encl2 _ (1003/256) (isub (-902237179/1250000000) (-88134347/125000000) (imul_py (-1783643703/2500000000) (-356703519/500000000) pt87.1 hd2.1 (by norm_num)) (imul_nx (-4166131/500000000) (4166131/500000000) pt87.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-3545912541/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6921650003/10000000000) := sin_encl2 _ (1003/256) (iadd (-3545912541/5000000000) (-6921650003/10000000000) (imul_py (-218968289/312500000) (-7006489837/10000000000) pt87.2 hd2.1 (by norm_num)) (imul_nx (-42419917/5000000000) (42419917/5000000000) pt87.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-902237179/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-88134347/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-3545912541/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6921650003/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1170057113/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2189006047/5000000000) := imul_px (-1170057113/2500000000) (-2189006047/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-4598480629/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4297851583/10000000000) := imul_px (-4598480629/10000000000) (-4297851583/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1329942887/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2810993953/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-4598480629/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4297851583/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp91 rp92 h1 h2
  have hx3r : (80748003217037583/5000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (186470759592655207267/11520000000000000000) := imul_nn (80748003217037583/5000000000000000) (186470759592655207267/11520000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (117401/32768) (118631/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (461/128) (615/32768) (by norm_num) hx3
  have hc3r : (-9043975327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4437882077/5000000000) := cos_encl2 _ (461/128) (isub (-9043975327/10000000000) (-4437882077/5000000000) (imul_py (-4480329419/5000000000) (-8959080643/10000000000) pt90.1 hd3.1 (by norm_num)) (imul_nx (-83316489/10000000000) (83316489/10000000000) pt90.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-575923413/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-266890787/625000000) := sin_encl2 _ (461/128) (iadd (-575923413/1250000000) (-266890787/625000000) (imul_py (-1109802719/2500000000) (-221921451/500000000) pt90.2 hd3.1 (by norm_num)) (imul_nx (-42044107/2500000000) (42044107/2500000000) pt90.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9043975327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4437882077/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-575923413/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-266890787/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4551543407/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-130327117/312500000) := imul_px (-4551543407/10000000000) (-130327117/312500000) hp3 hc3 (by norm_num)
  have hi3 : (-231875061/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2006469571/10000000000) := imul_px (-231875061/1000000000) (-2006469571/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (768228141/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (725760081/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-6917231239/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-3152160577/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp94 rp95 h1 h2
  have hx4r : (101892635542243413/5000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (11764995039805667587/576000000000000000) := imul_nn (101892635542243413/5000000000000000) (11764995039805667587/576000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1602963/1048576) (1652333/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3179/2048) (24685/1048576) (by norm_num) hx4
  have hc4r : (-49933711/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (210432847/5000000000) := cos_encl2 _ (3179/2048) (isub (-49933711/10000000000) (210432847/5000000000) (imul_nn (185440291/10000000000) (46372923/2500000000) pt93.1 hd4.1 (by norm_num)) (imul_px (-117687001/5000000000) (117687001/5000000000) pt93.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4995571113/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5001323119/5000000000) := sin_encl2 _ (3179/2048) (iadd (4995571113/5000000000) (5001323119/5000000000) (imul_nn (999550897/1000000000) (4999139747/5000000000) pt93.2 hd4.1 (by norm_num)) (imul_px (-545843/1250000000) (545843/1250000000) pt93.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-49933711/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (210432847/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4995571113/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5001323119/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-5248637/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (176952293/10000000000) := imul_px (-5248637/2500000000) (176952293/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (3852110713/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (841119247/2000000000) := imul_nn (3852110713/10000000000) (841119247/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (747233593/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (325694491/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1532560263/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2098724919/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp97 rp98 h1 h2
  have hx5r : (236587373127675549/10000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (27317472519132815767/1152000000000000000) := imul_nn (236587373127675549/10000000000000000) (27317472519132815767/1152000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2521395/524288) (2549965/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (9905/2048) (14285/524288) (by norm_num) hx5
  have hc5r : (241589801/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (376890351/2500000000) := cos_encl2 _ (9905/2048) (isub (241589801/2500000000) (376890351/2500000000) (imul_nn (123673069/1000000000) (618594959/5000000000) pt96.1 hd5.1 (by norm_num)) (imul_nx (-135185743/5000000000) (135185743/5000000000) pt96.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9956882001/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977156107/2000000000) := sin_encl2 _ (9905/2048) (iadd (-9956882001/10000000000) (-1977156107/2000000000) (imul_py (-1240396617/1250000000) (-6199681/6250000) pt96.2 hd5.1 (by norm_num)) (imul_px (-6741813/2000000000) (6741813/2000000000) pt96.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (241589801/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (376890351/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9956882001/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1977156107/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (319592479/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (275669649/5000000000) := imul_nn (319592479/10000000000) (275669649/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-728278173/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-817351639/2500000000) := imul_px (-728278173/2000000000) (-817351639/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (133353259/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2179811753/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-6706511391/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-214725259/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp100 rp101 h1 h2
  have hx6r : (263388641976386787/10000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (60824141998127304337/2304000000000000000) := imul_nn (263388641976386787/10000000000000000) (60824141998127304337/2304000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (39519/32768) (41505/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (633/512) (993/32768) (by norm_num) hx6
  have hc6r : (2994914971/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3568915497/10000000000) := cos_encl2 _ (633/512) (isub (2994914971/10000000000) (3568915497/10000000000) (imul_nn (328116159/1000000000) (1641334439/5000000000) pt99.1 hd6.1 (by norm_num)) (imul_px (-286246619/10000000000) (286246619/10000000000) pt99.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1868407019/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9545328001/10000000000) := sin_encl2 _ (633/512) (iadd (1868407019/2000000000) (9545328001/10000000000) (imul_nn (4720756473/5000000000) (188917003/200000000) pt99.2 hd6.1 (by norm_num)) (imul_px (-99477851/10000000000) (99477851/10000000000) pt99.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2994914971/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3568915497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1868407019/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9545328001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (873786477/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (5823203/50000000) := imul_nn (873786477/10000000000) (5823203/50000000) hp6 hc6 (by norm_num)
  have hi6 : (170350077/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3114917273/10000000000) := imul_nn (170350077/625000000) (3114917273/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1940612549/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3344452353/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3980910159/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1126607101/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp103 rp104 h1 h2
  have hx7r : (286048791910993713/10000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27523763944146389461/960000000000000000) := imul_nn (286048791910993713/10000000000000000) (27523763944146389461/960000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3640565/1048576) (3709707/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3589/1024) (34571/1048576) (by norm_num) hx7
  have hc7r : (-9464484767/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9225089463/10000000000) := cos_encl2 _ (3589/1024) (isub (-9464484767/10000000000) (-9225089463/10000000000) (imul_py (-467366361/500000000) (-934224701/1000000000) pt102.1 hd7.1 (by norm_num)) (imul_nx (-117157547/10000000000) (117157547/10000000000) pt102.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-3861692173/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-40542599/125000000) := sin_encl2 _ (3589/1024) (iadd (-3861692173/10000000000) (-40542599/125000000) (imul_py (-3553515703/10000000000) (-355158439/1000000000) pt102.2 hd7.1 (by norm_num)) (imul_nx (-30817647/1000000000) (30817647/1000000000) pt102.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-9464484767/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9225089463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-3861692173/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-40542599/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-701214547/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2420836417/10000000000) := imul_px (-701214547/2500000000) (-2420836417/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1144436193/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-425565521/5000000000) := imul_px (-1144436193/10000000000) (-425565521/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (-864245639/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14431499/156250000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-320334147/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-776086311/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp106 rp107 h1 h2
  have hx8r : (305677906626798447/10000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (352949851194094835891/11520000000000000000) := imul_nn (305677906626798447/10000000000000000) (352949851194094835891/11520000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5699059/1048576) (5772813/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (11203/2048) (36877/1048576) (by norm_num) hx8
  have hc8r : (264549897/400000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7128880437/10000000000) := cos_encl2 _ (11203/2048) (isub (264549897/400000000) (7128880437/10000000000) (imul_nn (1373837721/2000000000) (6873439257/10000000000) pt105.1 hd8.1 (by norm_num)) (imul_nx (-12772059/500000000) (12772059/500000000) pt105.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7329151/9765625) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1754274933/2500000000) := sin_encl2 _ (11203/2048) (iadd (-7329151/9765625) (-1754274933/2500000000) (imul_py (-7263321059/10000000000) (-7258829297/10000000000) pt105.2 hd8.1 (by norm_num)) (imul_px (-48345913/2000000000) (48345913/2000000000) pt105.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (264549897/400000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7128880437/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7329151/9765625) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1754274933/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (791667831/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (485881421/2500000000) := imul_nn (791667831/5000000000) (485881421/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-409215971/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1679898481/10000000000) := imul_px (-409215971/2000000000) (-1679898481/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (719090023/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (143357081/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-7171426207/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-191369749/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp109 rp110 h1 h2
  have hx9r : (80748003217071687/2500000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (372941519185159861363/11520000000000000000) := imul_nn (80748003217071687/2500000000000000) (372941519185159861363/11520000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (926177/1048576) (1004063/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1885/2048) (38943/1048576) (by norm_num) hx9
  have hc9r : (2877595899/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3175254053/5000000000) := cos_encl2 _ (1885/2048) (isub (2877595899/5000000000) (3175254053/5000000000) (imul_nn (756345257/1250000000) (756867231/1250000000) pt108.1 hd9.1 (by norm_num)) (imul_px (-147785129/5000000000) (147785129/5000000000) pt108.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (772813779/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2045843577/2500000000) := sin_encl2 _ (1885/2048) (iadd (772813779/1000000000) (2045843577/2500000000) (imul_nn (7953011757/10000000000) (7958500341/10000000000) pt108.2 hd9.1 (by norm_num)) (imul_px (-224873967/10000000000) (224873967/10000000000) pt108.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2877595899/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3175254053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (772813779/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2045843577/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (254125237/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1608448643/10000000000) := imul_nn (254125237/2000000000) (1608448643/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1706211467/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2072674671/10000000000) := imul_nn (1706211467/10000000000) (2072674671/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (124357263/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4475590263/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-273260737/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1355784527/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp112 rp113 h1 h2
  have hx10r : (33848000866998717/1000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65137445931551635259/1920000000000000000) := imul_nn (33848000866998717/1000000000000000) (65137445931551635259/1920000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (2550211/1048576) (2632253/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (5061/2048) (41021/1048576) (by norm_num) hx10
  have hc10r : (-8078781261/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7586671413/10000000000) := cos_encl2 _ (5061/2048) (isub (-8078781261/10000000000) (-7586671413/10000000000) (imul_py (-7835724339/10000000000) (-1565945667/2000000000) pt111.1 hd10.1 (by norm_num)) (imul_px (-121528461/5000000000) (121528461/5000000000) pt111.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2950855669/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6519543253/10000000000) := sin_encl2 _ (5061/2048) (iadd (2950855669/5000000000) (6519543253/10000000000) (imul_nn (6208250157/10000000000) (3106502217/5000000000) pt111.2 hd10.1 (by norm_num)) (imul_nx (-306538819/10000000000) (306538819/10000000000) pt111.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-8078781261/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7586671413/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2950855669/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6519543253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1915781963/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-389485231/2500000000) := imul_px (-1915781963/10000000000) (-389485231/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (605965193/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (773014083/5000000000) := imul_nn (605965193/5000000000) (773014083/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (14786849/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2917649339/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-2126642177/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-145692611/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp115 rp116 h1 h2
  have hx11r : (176245302550611399/5000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (45222439815337478531/1280000000000000000) := imul_nn (176245302550611399/5000000000000000) (45222439815337478531/1280000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (4019149/1048576) (4104243/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (7933/2048) (42547/1048576) (by norm_num) hx11
  have hc11r : (-7709951739/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7161476647/10000000000) := cos_encl2 _ (7933/2048) (isub (-7709951739/10000000000) (-7161476647/10000000000) (imul_py (-7438776013/10000000000) (-7432652373/10000000000) pt114.1 hd11.1 (by norm_num)) (imul_nx (-135587863/5000000000) (135587863/5000000000) pt114.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-1746248607/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-796977693/1250000000) := sin_encl2 _ (7933/2048) (iadd (-1746248607/2500000000) (-796977693/1250000000) (imul_py (-835394849/1250000000) (-333882859/500000000) pt114.2 hd11.1 (by norm_num)) (imul_nx (-75458909/2500000000) (75458909/2500000000) pt114.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-7709951739/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-7161476647/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-1746248607/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-796977693/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-215323549/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-43042233/312500000) := imul_px (-215323549/1250000000) (-43042233/312500000) hp11 hc11 (by norm_num)
  have hi11 : (-1560615517/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-613124047/5000000000) := imul_px (-1560615517/10000000000) (-613124047/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-1648654147/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1540297883/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-5813899871/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1195894491/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_nx (-577611707/10000000000) (309122653/5000000000) hM hS11 (by norm_num)
  have e2 := imul_px (-85660648161/10000000000) (-7031859607/2000000000) hT hI11 (by norm_num)
  have e3 := icmul (-2368559039/1250000000) (-473464563/312500000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-5259336609/500000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-9938383749/2000000000) := iadd (-5259336609/500000000) (-9938383749/2000000000) (iadd (-21559564967/2500000000) (-34541052729/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-24290886661/10000000000) (907775627/400000000) hT hS11 (by norm_num)
  have f2 := imul_nx (93429257/1250000000) (545053113/2500000000) hM hI11 (by norm_num)
  have f3 := icmul (-17166770687/10000000000) (-6744364517/5000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (-12982370079/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (19556863653/5000000000) := isub (-12982370079/10000000000) (19556863653/5000000000) (isub (-26471099113/10000000000) (21946956619/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (43042233/1000000000) (645970647/10000000000) hM hr11 (by norm_num)
  have u2 := imul_px (-1437109123/625000000) (-18025846981/10000000000) hT hi11 (by norm_num)
  have hY := iadd (-11281661819/5000000000) (-8689938167/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-25380216627/10000000000) (-20247066403/10000000000) hT hr11 (by norm_num)
  have v2 := imul_nx (383202529/10000000000) (585230819/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-12982723723/5000000000) (-5157567233/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1086708565757/5000000000) (-692113/3200) hm hsq (by norm_num)
  have hwi := imul_nn (147/40) (11050325521/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (297900890083/10000000000) (93597578043/2500000000) hw hr11 (by norm_num)
  have g2 := imul_px (-4311327369/5000000000) (-901292349/2000000000) hwi hi11 (by norm_num)
  have hZ := iadd (57855647069/2000000000) (369883850427/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2379395309/2500000000) (-25308833/50000000) hwi hr11 (by norm_num)
  have g4 := imul_nx (265219452213/10000000000) (84796712509/2500000000) hw hi11 (by norm_num)
  have hZI := isub (-43588053909/1250000000) (-270281218813/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-94305292231/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-35608106543/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-106178717/200000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (25024433019/5000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (35608106543/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (35608106543/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 11 σ t (5/8) (11/16) (169733/11520) (3748433/16777216) (35608106543/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (169733/11520) ≤ t) (h4 : t ≤ (85061/5760)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (169733/11520) ≤ t ∧ t ≤ (85061/5760) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp88 rp89 h1 h2
  have hx2r : (6536108355434617959/640000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (29479896162842550437/2880000000000000000) := imul_nn (6536108355434617959/640000000000000000) (29479896162842550437/2880000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4120361/1048576) (4145367/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1009/256) (12503/1048576) (by norm_num) hx2
  have hc2r : (-7053924697/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6882388229/10000000000) := cos_encl2 _ (1009/256) (isub (-7053924697/10000000000) (-6882388229/10000000000) (imul_py (-139368083/200000000) (-870988597/1250000000) pt117.1 hd2.1 (by norm_num)) (imul_nx (-85520547/10000000000) (85520547/10000000000) pt117.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7255351887/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1417732489/2000000000) := sin_encl2 _ (1009/256) (iadd (-7255351887/10000000000) (-1417732489/2000000000) (imul_py (-7172262099/10000000000) (-7171752233/10000000000) pt117.2 hd2.1 (by norm_num)) (imul_nx (-20772447/2500000000) (20772447/2500000000) pt117.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7053924697/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6882388229/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7255351887/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1417732489/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-285869079/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2136736409/5000000000) := imul_px (-285869079/625000000) (-2136736409/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-2352257333/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1100388603/2500000000) := imul_px (-2352257333/5000000000) (-1100388603/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (339130921/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2863263591/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-2352257333/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1100388603/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp91 rp92 h1 h2
  have hx3r : (93235379796173061737/5760000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (93449059886473723939/5760000000000000000) := imul_nn (93235379796173061737/5760000000000000000) (93449059886473723939/5760000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (3795757/1048576) (3835091/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1863/512) (19667/1048576) (by norm_num) hx3
  have hc3r : (-4439615311/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8698805571/10000000000) := cos_encl2 _ (1863/512) (isub (-4439615311/5000000000) (-8698805571/10000000000) (imul_py (-70318329/80000000) (-2197061267/2500000000) pt118.1 hd3.1 (by norm_num)) (imul_nx (-89439497/10000000000) (89439497/10000000000) pt118.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2466731643/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4602903413/10000000000) := sin_encl2 _ (1863/512) (iadd (-2466731643/5000000000) (-4602903413/10000000000) (imul_py (-476860273/1000000000) (-4767763969/10000000000) pt118.2 hd3.1 (by norm_num)) (imul_nx (-41215139/2500000000) (41215139/2500000000) pt118.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4439615311/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8698805571/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2466731643/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4602903413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1117158167/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4087319967/10000000000) := imul_px (-1117158167/2500000000) (-4087319967/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2482854219/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1081386339/5000000000) := imul_px (-2482854219/10000000000) (-1081386339/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (239365517/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (327841443/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1437473777/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-656432709/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp94 rp95 h1 h2
  have hx4r : (39216650132634016369/1920000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (5895979232564733379/288000000000000000) := imul_nn (39216650132634016369/1920000000000000000) (5895979232564733379/288000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (826091/524288) (850709/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (3275/2048) (12309/524288) (by norm_num) hx4
  have hc4r : (-16184099/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-48450373/10000000000) := cos_encl2 _ (3275/2048) (isub (-16184099/312500000) (-48450373/10000000000) (imul_py (-283209797/10000000000) (-8847867/312500000) pt119.1 hd4.1 (by norm_num)) (imul_px (-234681371/10000000000) (234681371/10000000000) pt119.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9986584859/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10002637881/10000000000) := sin_encl2 _ (3275/2048) (iadd (9986584859/10000000000) (10002637881/10000000000) (imul_nn (9993233933/10000000000) (9995988807/10000000000) pt119.2 hd4.1 (by norm_num)) (imul_nx (-3324537/5000000000) (3324537/5000000000) pt119.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-16184099/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-48450373/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9986584859/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10002637881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-108873247/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-9340083/5000000000) := imul_px (-108873247/5000000000) (-9340083/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (481294201/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2102796361/5000000000) := imul_nn (481294201/1250000000) (2102796361/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (369857787/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1620527049/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3337015277/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-73710449/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp97 rp98 h1 h2
  have hx5r : (91058241730339578137/3840000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (13690039826963268439/576000000000000000) := imul_nn (91058241730339578137/3840000000000000000) (13690039826963268439/576000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2549807/524288) (2578385/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (313/64) (14289/524288) (by norm_num) hx5
  have hc5r : (188007031/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2041161591/10000000000) := cos_encl2 _ (313/64) (isub (188007031/1250000000) (2041161591/10000000000) (imul_nn (177227969/1000000000) (1772938149/10000000000) pt120.1 hd5.1 (by norm_num)) (imul_nx (-134111721/5000000000) (134111721/5000000000) pt120.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9889899509/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9789604729/10000000000) := sin_encl2 _ (313/64) (iadd (-9889899509/10000000000) (-9789604729/10000000000) (imul_py (-9841579667/10000000000) (-9837924571/10000000000) pt120.2 hd5.1 (by norm_num)) (imul_px (-24159921/5000000000) (24159921/5000000000) pt120.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (188007031/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2041161591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9889899509/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9789604729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (3886083/78125000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (746485413/10000000000) := imul_nn (3886083/78125000) (746485413/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-3616894297/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-809399869/2500000000) := imul_px (-3616894297/10000000000) (-809399869/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (618567099/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1183506231/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-3476954787/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1399083461/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp100 rp101 h1 h2
  have hx6r : (304120709990326928693/11520000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (30481770442416658129/1152000000000000000) := imul_nn (304120709990326928693/11520000000000000000) (30481770442416658129/1152000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (664071/524288) (695801/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (83/64) (15865/524288) (by norm_num) hx6
  have hc6r : (1206264361/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2996405529/10000000000) := cos_encl2 _ (83/64) (isub (1206264361/5000000000) (2996405529/10000000000) (imul_nn (2703847881/10000000000) (270508637/1000000000) pt121.1 hd6.1 (by norm_num)) (imul_px (-291319159/10000000000) (291319159/10000000000) pt121.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9540911661/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2427257907/2500000000) := sin_encl2 _ (83/64) (iadd (9540911661/10000000000) (2427257907/2500000000) (imul_nn (150355747/156250000) (9627175481/10000000000) pt121.2 hd6.1 (by norm_num)) (imul_px (-81856147/10000000000) (81856147/10000000000) pt121.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1206264361/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2996405529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9540911661/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2427257907/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (703871393/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (977813999/10000000000) := imul_nn (703871393/10000000000) (977813999/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (2783624801/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3168338513/10000000000) := imul_nn (2783624801/10000000000) (3168338513/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1941005591/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3344826461/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4170284773/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2427995331/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp103 rp104 h1 h2
  have hx7r : (330285167329446910807/11520000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13793421932405814037/480000000000000000) := imul_nn (330285167329446910807/11520000000000000000) (13793421932405814037/480000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3709697/1048576) (3778815/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (7313/2048) (34559/1048576) (by norm_num) hx7
  have hc7r : (-923011087/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-559428879/625000000) := cos_encl2 _ (7313/2048) (isub (-923011087/1000000000) (-559428879/625000000) (imul_py (-2273238933/2500000000) (-4544008601/5000000000) pt122.1 hd7.1 (by norm_num)) (imul_nx (-68577569/5000000000) (68577569/5000000000) pt122.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-892238957/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-964890693/2500000000) := sin_encl2 _ (7313/2048) (iadd (-892238957/2000000000) (-964890693/2500000000) (imul_py (-416150887/1000000000) (-4159248687/10000000000) pt122.2 hd7.1 (by norm_num)) (imul_nx (-59937183/2000000000) (59937183/2000000000) pt122.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-923011087/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-559428879/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-892238957/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-964890693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-683850011/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1174437003/5000000000) := imul_px (-683850011/2500000000) (-1174437003/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-661051237/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-506410813/5000000000) := imul_px (-661051237/5000000000) (-506410813/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (-794394453/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (199190491/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5492387247/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-3440816957/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp106 rp107 h1 h2
  have hx8r : (352949851193784903433/11520000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (176879376976904319347/5760000000000000000) := imul_nn (352949851193784903433/11520000000000000000) (176879376976904319347/5760000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5772687/1048576) (5846641/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (11347/2048) (36977/1048576) (by norm_num) hx8
  have hc8r : (7123684419/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3802604759/5000000000) := cos_encl2 _ (11347/2048) (isub (7123684419/10000000000) (3802604759/5000000000) (imul_nn (368107837/500000000) (7366737197/10000000000) pt123.1 hd8.1 (by norm_num)) (imul_nx (-238472321/10000000000) (238472321/10000000000) pt123.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-877783029/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6498498019/10000000000) := sin_encl2 _ (11347/2048) (iadd (-877783029/1250000000) (-6498498019/10000000000) (imul_py (-6762483499/10000000000) (-211196211/312500000) pt123.2 hd8.1 (by norm_num)) (imul_px (-259780733/10000000000) (259780733/10000000000) pt123.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (7123684419/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (3802604759/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-877783029/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6498498019/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (106588433/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2073385879/10000000000) := imul_nn (106588433/625000000) (2073385879/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-957229611/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-388936219/2500000000) := imul_px (-957229611/5000000000) (-388936219/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (36440819/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1534669167/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-7406846469/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-4996561833/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp109 rp110 h1 h2
  have hx9r : (93235379796212439793/2880000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (186898119772871998771/5760000000000000000) := imul_nn (93235379796212439793/2880000000000000000) (186898119772871998771/5760000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (1003975/1048576) (1081913/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2037/2048) (38969/1048576) (by norm_num) hx9
  have hc9r : (513273973/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5759780143/10000000000) := cos_encl2 _ (2037/2048) (isub (513273973/1000000000) (5759780143/10000000000) (imul_nn (544437877/1000000000) (5448141103/10000000000) pt124.1 hd9.1 (by norm_num)) (imul_px (-60867/1953125) (60867/1953125) pt124.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (4088652181/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8588041739/10000000000) := sin_encl2 _ (2037/2048) (iadd (4088652181/5000000000) (8588041739/10000000000) (imul_nn (261868051/312500000) (8385568469/10000000000) pt124.2 hd9.1 (by norm_num)) (imul_px (-20247327/1000000000) (20247327/1000000000) pt124.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (513273973/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5759780143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (4088652181/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (8588041739/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (226640353/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1458829813/10000000000) := imul_nn (226640353/2000000000) (1458829813/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (451344517/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (87006733/400000000) := imul_nn (451344517/2500000000) (87006733/400000000) hp9 hs9 (by norm_num)
  have hS9 : (12776389/62500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4528168147/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5601468401/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-705348377/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp112 rp113 h1 h2
  have hx10r : (39082467558899953963/1152000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32643365099207070203/960000000000000000) := imul_nn (39082467558899953963/1152000000000000000) (32643365099207070203/960000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (657935/262144) (678385/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1305/512) (10225/262144) (by norm_num) hx10
  have hc10r : (-1702379931/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8069779651/10000000000) := cos_encl2 _ (1305/512) (isub (-1702379931/2000000000) (-8069779651/10000000000) (imul_py (-8293994299/10000000000) (-8287685007/10000000000) pt125.1 hd10.1 (by norm_num)) (imul_px (-54476339/2500000000) (54476339/2500000000) pt125.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1051760247/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (59100701/100000000) := sin_encl2 _ (1305/512) (iadd (1051760247/2000000000) (59100701/100000000) (imul_nn (2791155401/5000000000) (5586560533/10000000000) pt125.2 hd10.1 (by norm_num)) (imul_nx (-323509567/10000000000) (323509567/10000000000) pt125.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-1702379931/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8069779651/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1051760247/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (59100701/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-80739623/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-207143543/1250000000) := imul_px (-80739623/400000000) (-207143543/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (43196291/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (350374807/2500000000) := imul_nn (43196291/400000000) (350374807/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (5146333/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2871019803/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-2260780563/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-35497357/250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1076632427/10000000000) (-1608229/2000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-66772310927/10000000000) (-10460195999/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (-80739623/40000000) (-207143543/125000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-5502115569/625000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (-37499916583/10000000000) := iadd (-5502115569/625000000) (-37499916583/10000000000) (iadd (-33924471677/5000000000) (-20928433143/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (75824873/2000000000) (42397884629/10000000000) hT hS10 (by norm_num)
  have f2 := imul_nx (221858481/5000000000) (1695585423/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (43196291/40000000) (350374807/250000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (-7665726669/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (31155094917/10000000000) := isub (-7665726669/5000000000) (31155094917/10000000000) (isub (-658230529/5000000000) (41954167667/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (517858857/10000000000) (378466983/5000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (15911102561/10000000000) (20696688513/10000000000) hT hi10 (by norm_num)
  have hY := iadd (8214480709/5000000000) (21453622479/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-29808129653/10000000000) (-24416038183/10000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-525562211/10000000000) (-337471023/10000000000) hM hi10 (by norm_num)
  have hYI := isub (-2947065863/1000000000) (-5972618993/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2183378942721/10000000000) (-2172792131513/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (18417209201/5000000000) (55378255209/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (360063888259/10000000000) (220356490877/5000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (99444391/250000000) (7761258193/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (364041663899/10000000000) (448474239947/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-558902431/500000000) (-1220801909/2000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-153000195133/5000000000) (-58660350747/2500000000) hw hi10 (by norm_num)
  have hZI := isub (218225932/9765625) (299896380721/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-23931744953/2500000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (-41977111959/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1524020733/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (48389560739/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (41977111959/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_neg (d := (41977111959/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 10 σ t (5/8) (11/16) (85061/5760) (3978507/16777216) (41977111959/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (147/10) ≤ t) (h4 : t ≤ (85061/5760)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/10) ≤ t ∧ t ≤ (85061/5760) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp127 rp128 h1 h2
  have hx2r : (50946317771087529/5000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (29479896162842550437/2880000000000000000) := imul_nn (50946317771087529/5000000000000000) (29479896162842550437/2880000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4095819/1048576) (4145333/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (503/128) (24757/1048576) (by norm_num) hx2
  have hc2r : (-7219372021/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1720652463/2500000000) := cos_encl2 _ (503/128) (isub (-7219372021/10000000000) (-1720652463/2500000000) (imul_py (-110187089/156250000) (-7050008177/10000000000) pt126.1 hd2.1 (by norm_num)) (imul_nx (-6695933/400000000) (6695933/400000000) pt126.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-3628304209/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-216301139/312500000) := sin_encl2 _ (503/128) (iadd (-3628304209/5000000000) (-216301139/312500000) (imul_py (-7090110507/10000000000) (-7088134359/10000000000) pt126.2 hd2.1 (by norm_num)) (imul_nx (-166497911/10000000000) (166497911/10000000000) pt126.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7219372021/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1720652463/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-3628304209/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-216301139/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-44827179/100000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4092423351/10000000000) := imul_px (-44827179/100000000) (-4092423351/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-4505839061/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4115628699/10000000000) := imul_px (-4505839061/10000000000) (-4115628699/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (55172821/100000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5907576649/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-4505839061/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4115628699/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp130 rp131 h1 h2
  have hx3r : (80748003217037583/5000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (93449059886473723939/5760000000000000000) := imul_nn (80748003217037583/5000000000000000) (93449059886473723939/5760000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (3756845/1048576) (3835091/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (3707/1024) (39123/1048576) (by norm_num) hx3
  have hc3r : (-4524278533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1739754057/2000000000) := cos_encl2 _ (3707/1024) (isub (-4524278533/5000000000) (-1739754057/2000000000) (imul_py (-4438376483/5000000000) (-1774114877/2000000000) pt129.1 hd3.1 (by norm_num)) (imul_nx (-1718041/100000000) (1718041/100000000) pt129.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-4935896407/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-533787173/1250000000) := sin_encl2 _ (3707/1024) (iadd (-4935896407/10000000000) (-533787173/1250000000) (imul_py (-184187977/400000000) (-2300747183/5000000000) pt129.2 hd3.1 (by norm_num)) (imul_nx (-165598491/5000000000) (165598491/5000000000) pt129.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4524278533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1739754057/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-4935896407/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-533787173/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-425166089/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-954018491/2500000000) := imul_px (-425166089/1000000000) (-954018491/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-463847607/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-936670939/5000000000) := imul_px (-463847607/2000000000) (-936670939/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (126562121/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (418300537/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-853134637/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-5988970577/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp133 rp134 h1 h2
  have hx4r : (101892635542243413/5000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (5895979232564733379/288000000000000000) := imul_nn (101892635542243413/5000000000000000) (5895979232564733379/288000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (801515/524288) (850709/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (3227/2048) (24597/524288) (by norm_num) hx4
  have hc4r : (-64752177/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (105081563/2500000000) := cos_encl2 _ (3227/2048) (isub (-64752177/1250000000) (105081563/2500000000) (imul_py (-1954899/400000000) (-48818689/10000000000) pt132.1 hd4.1 (by norm_num)) (imul_px (-469144941/10000000000) (469144941/10000000000) pt132.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9986582737/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10002173429/10000000000) := sin_encl2 _ (3227/2048) (iadd (9986582737/10000000000) (10002173429/10000000000) (imul_nn (1248609449/1250000000) (4999940287/5000000000) pt132.2 hd4.1 (by norm_num)) (imul_nx (-458571/2000000000) (458571/2000000000) pt132.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-64752177/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (105081563/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9986582737/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10002173429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-199723109/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (162057999/10000000000) := imul_px (-199723109/10000000000) (162057999/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1765394319/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (964091701/2500000000) := imul_nn (1765394319/5000000000) (964091701/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1065898101/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (563390171/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1647144229/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2132603773/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp136 rp137 h1 h2
  have hx5r : (236587373127675549/10000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (13690039826963268439/576000000000000000) := imul_nn (236587373127675549/10000000000000000) (13690039826963268439/576000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2521395/524288) (2578637/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (9961/2048) (28621/524288) (by norm_num) hx5
  have hc5r : (483062063/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (409537921/2000000000) := cos_encl2 _ (9961/2048) (isub (483062063/5000000000) (409537921/2000000000) (imul_nn (1505783347/10000000000) (94251899/625000000) pt135.1 hd5.1 (by norm_num)) (imul_nx (-539659221/10000000000) (539659221/10000000000) pt135.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9967962007/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2447146127/2500000000) := sin_encl2 _ (9961/2048) (iadd (-9967962007/10000000000) (-2447146127/2500000000) (imul_py (-617852393/625000000) (-9870908227/10000000000) pt135.2 hd5.1 (by norm_num)) (imul_px (-82323719/10000000000) (82323719/10000000000) pt135.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (483062063/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (409537921/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9967962007/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2447146127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (288938339/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (338604313/5000000000) := imul_nn (288938339/10000000000) (338604313/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-824147107/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2927467891/10000000000) := imul_px (-824147107/2500000000) (-2927467891/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (33870911/250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (293076931/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-3295438443/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-316254479/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp139 rp140 h1 h2
  have hx6r : (263388641976386787/10000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (30481770442416658129/1152000000000000000) := imul_nn (263388641976386787/10000000000000000) (30481770442416658129/1152000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (632327/524288) (695801/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1297/1024) (31737/524288) (by norm_num) hx6
  have hc6r : (2412218947/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3572793421/10000000000) := cos_encl2 _ (1297/1024) (isub (2412218947/10000000000) (3572793421/10000000000) (imul_nn (11678759/39062500) (187203129/625000000) pt138.1 hd6.1 (by norm_num)) (imul_px (-577543357/10000000000) (577543357/10000000000) pt138.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9342091091/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4861098771/5000000000) := sin_encl2 _ (1297/1024) (iadd (9342091091/10000000000) (4861098771/5000000000) (imul_nn (2380851033/2500000000) (9540884501/10000000000) pt138.2 hd6.1 (by norm_num)) (imul_px (-181313041/10000000000) (181313041/10000000000) pt138.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2412218947/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3572793421/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9342091091/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4861098771/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (78652591/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (521193723/5000000000) := imul_nn (78652591/1250000000) (521193723/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (2436858961/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (709129767/2500000000) := imul_nn (2436858961/10000000000) (709129767/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (124003573/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (993289189/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-166160717/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-555888149/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp142 rp143 h1 h2
  have hx7r : (286048791910993713/10000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13793421932405814037/480000000000000000) := imul_nn (286048791910993713/10000000000000000) (13793421932405814037/480000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3640797/1048576) (3779107/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3623/1024) (69155/1048576) (by norm_num) hx7
  have hc7r : (-592431499/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178989069/200000000) := cos_encl2 _ (3623/1024) (isub (-592431499/625000000) (-178989069/200000000) (imul_py (-9224209077/10000000000) (-9204148357/10000000000) pt141.1 hd7.1 (by norm_num)) (imul_nx (-254694907/10000000000) (254694907/10000000000) pt141.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-4470209569/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3245112797/10000000000) := sin_encl2 _ (3623/1024) (iadd (-4470209569/10000000000) (-3245112797/10000000000) (imul_py (-482732569/1250000000) (-1926730907/5000000000) pt141.2 hd7.1 (by norm_num)) (imul_nx (-608349017/10000000000) (608349017/10000000000) pt141.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-592431499/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-178989069/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-4470209569/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3245112797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-2487444931/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2079565997/10000000000) := imul_px (-2487444931/10000000000) (-2079565997/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-586534063/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-94257519/1250000000) := imul_px (-586534063/5000000000) (-94257519/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (-503387763/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1893590759/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5327086051/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-744403187/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp145 rp146 h1 h2
  have hx8r : (305677906626798447/10000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (176879376976904319347/5760000000000000000) := imul_nn (305677906626798447/10000000000000000) (176879376976904319347/5760000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5699059/1048576) (5846541/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (11275/2048) (73741/1048576) (by norm_num) hx8
  have hc8r : (206668331/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7617977143/10000000000) := cos_encl2 _ (11275/2048) (isub (206668331/312500000) (7617977143/10000000000) (imul_nn (3553436581/5000000000) (7124490573/10000000000) pt144.1 hd8.1 (by norm_num)) (imul_nx (-49348657/1000000000) (49348657/1000000000) pt144.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-234945857/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3249428541/5000000000) := sin_encl2 _ (11275/2048) (iadd (-234945857/312500000) (-3249428541/5000000000) (imul_py (-438577397/625000000) (-3499943077/5000000000) pt144.2 hd8.1 (by norm_num)) (imul_px (-31314317/625000000) (31314317/625000000) pt144.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (206668331/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7617977143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-234945857/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3249428541/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1390292403/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (113984451/625000000) := imul_nn (1390292403/10000000000) (113984451/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-1799880611/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-683107777/5000000000) := imul_px (-1799880611/10000000000) (-683107777/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (2771577/31250000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (148693679/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-3563483331/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2171914151/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp148 rp149 h1 h2
  have hx9r : (80748003217071687/2500000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (186898119772871998771/5760000000000000000) := imul_nn (80748003217071687/2500000000000000) (186898119772871998771/5760000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (926177/1048576) (1081887/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1961/2048) (77855/1048576) (by norm_num) hx9
  have hc9r : (1283114921/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (636267979/1000000000) := cos_encl2 _ (1961/2048) (isub (1283114921/2500000000) (636267979/1000000000) (imul_nn (2869818743/5000000000) (1438875497/2500000000) pt147.1 hd9.1 (by norm_num)) (imul_px (-303588901/5000000000) (303588901/5000000000) pt147.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (1931946807/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (67226569/78125000) := sin_encl2 _ (1961/2048) (iadd (1931946807/2500000000) (67226569/78125000) (imul_nn (8155123547/10000000000) (8177664513/10000000000) pt147.2 hd9.1 (by norm_num)) (imul_px (-427336319/10000000000) (427336319/10000000000) pt147.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1283114921/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (636267979/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (1931946807/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (67226569/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (987741493/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1404748747/10000000000) := imul_nn (987741493/10000000000) (1404748747/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (148721209/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (474951771/2500000000) := imul_nn (148721209/1000000000) (474951771/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (1874646133/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2561045361/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1409938643/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1222010609/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp151 rp152 h1 h2
  have hx10r : (33848000866998717/1000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32643365099207070203/960000000000000000) := imul_nn (33848000866998717/1000000000000000) (32643365099207070203/960000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (39845/16384) (42395/16384) hx10r (by norm_num)
  have hd10 := dtrig _ (1285/512) (1275/16384) (by norm_num) hx10
  have hc10r : (-1705823451/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7585444127/10000000000) := cos_encl2 _ (1285/512) (isub (-1705823451/2000000000) (-7585444127/10000000000) (imul_py (-50434361/62500000) (-4022531811/5000000000) pt150.1 hd10.1 (by norm_num)) (imul_px (-91923899/2000000000) (91923899/2000000000) pt150.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2630174989/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (653416753/1000000000) := sin_encl2 _ (1285/512) (iadd (2630174989/5000000000) (653416753/1000000000) (imul_nn (1472079219/2500000000) (738275079/1250000000) pt150.2 hd10.1 (by norm_num)) (imul_nx (-313983449/5000000000) (313983449/5000000000) pt150.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-1705823451/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7585444127/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2630174989/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (653416753/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-35029539/200000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-269780531/2000000000) := imul_px (-35029539/200000000) (-269780531/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (467718167/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (134180871/1000000000) := imul_nn (467718167/5000000000) (134180871/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (123169183/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3773188067/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-2352159119/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-275553127/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1179121271/10000000000) (-6158459/2000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-2778847317/400000000) (-16202523867/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (-35029539/20000000) (-269780531/200000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-2755158553/312500000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (-3715292839/1250000000) := iadd (-2755158553/312500000) (-3715292839/1250000000) (iadd (-17662576049/2500000000) (-8116658081/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (181058699/1000000000) (55720685793/10000000000) hT hS10 (by norm_num)
  have f2 := imul_nx (275553127/10000000000) (29401989/200000000) hM hI10 (by norm_num)
  have f3 := icmul (467718167/500000000) (134180871/100000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (-326939989/250000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (23045384663/5000000000) := isub (-326939989/250000000) (23045384663/5000000000) (isub (17024377/500000000) (27722566333/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (337225663/10000000000) (547336547/10000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (13750914109/10000000000) (4953801679/2500000000) hT hi10 (by norm_num)
  have hY := iadd (3522034943/2500000000) (20362543263/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1034599867/400000000) (-4957217257/2500000000) hT hr10 (by norm_num)
  have v2 := imul_py (-209657611/5000000000) (-233859083/10000000000) hM hi10 (by norm_num)
  have hYI := isub (-3203892199/1250000000) (-9704776903/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2183144567721/10000000000) (-346019/1600) hm hsq (by norm_num)
  have hwi := imul_nn (441/80) (18459418403/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (145858108681/5000000000) (382372738889/10000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (5156592791/10000000000) (4953801679/5000000000) hwi hi10 (by norm_num)
  have hZ := iadd (296872810153/10000000000) (392280342247/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-6466249169/5000000000) (-1487165177/2000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-572141093/19531250) (-202299215533/10000000000) hw hi10 (by norm_num)
  have hZI := isub (37873343439/2000000000) (285500413731/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-23968101311/2500000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (-6699481949/2000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1794766681/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (61285508237/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6699481949/2000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_neg (d := (6699481949/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 10 σ t (11/16) (3/4) (85061/5760) (1722623/8388608) (6699481949/2000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (85061/5760) ≤ t) (h4 : t ≤ (8545/576)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (85061/5760) ≤ t ∧ t ≤ (8545/576) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp88 rp89 h1 h2
  have hx2r : (3275544018085016103/320000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (592294265789232653/57600000000000000) := imul_nn (3275544018085016103/320000000000000000) (592294265789232653/57600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4144439/1048576) (4193993/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8143/2048) (24777/1048576) (by norm_num) hx2
  have hc2r : (-6890699171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6538664161/10000000000) := cos_encl2 _ (8143/2048) (isub (-6890699171/10000000000) (-6538664161/10000000000) (imul_py (-839452383/1250000000) (-1678436067/2500000000) pt153.1 hd2.1 (by norm_num)) (imul_nx (-175080107/10000000000) (175080107/10000000000) pt153.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7568169133/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7248731371/10000000000) := sin_encl2 _ (8143/2048) (iadd (-7568169133/10000000000) (-7248731371/10000000000) (imul_py (-7409484503/10000000000) (-7407416001/10000000000) pt153.2 hd2.1 (by norm_num)) (imul_nx (-15868463/1000000000) (15868463/1000000000) pt153.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-6890699171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6538664161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7568169133/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7248731371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2234033291/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4060044657/10000000000) := imul_px (-2234033291/5000000000) (-4060044657/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-4907351599/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4500945813/10000000000) := imul_px (-4907351599/10000000000) (-4500945813/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2765966709/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5939955343/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-4907351599/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4500945813/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp91 rp92 h1 h2
  have hx3r : (46724529943159413929/2880000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1877528401335319291/115200000000000000) := imul_nn (46724529943159413929/2880000000000000000) (1877528401335319291/115200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (3834695/1048576) (3912889/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (3783/1024) (39097/1048576) (by norm_num) hx3
  have hc3r : (-8706633781/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2077299727/2500000000) := cos_encl2 _ (3783/1024) (isub (-8706633781/10000000000) (-2077299727/2500000000) (imul_py (-4255437183/5000000000) (-8504958323/10000000000) pt154.1 hd3.1 (by norm_num)) (imul_nx (-39151883/2000000000) (39151883/2000000000) pt154.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-5567574561/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232313859/2500000000) := sin_encl2 _ (3783/1024) (iadd (-5567574561/10000000000) (-1232313859/2500000000) (imul_py (-5250239761/10000000000) (-1311647559/2500000000) pt154.2 hd3.1 (by norm_num)) (imul_nx (-793337/25000000) (793337/25000000) pt154.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8706633781/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2077299727/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-5567574561/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1232313859/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-21908851/50000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1952127469/5000000000) := imul_px (-21908851/50000000) (-1952127469/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1400991067/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2316116161/10000000000) := imul_px (-1400991067/5000000000) (-2316116161/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (575081609/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (407140081/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-7709333733/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-3408530987/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp94 rp95 h1 h2
  have hx4r : (19653264108523281073/960000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (118458853157770651/5760000000000000) := imul_nn (19653264108523281073/960000000000000000) (118458853157770651/5760000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1701411/1048576) (1799645/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3419/2048) (49117/1048576) (by norm_num) hx4
  have hc4r : (-362728343/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2070217/40000000) := cos_encl2 _ (3419/2048) (isub (-362728343/2500000000) (-2070217/40000000) (imul_py (-492386997/5000000000) (-245923407/2500000000) pt155.1 hd4.1 (by norm_num)) (imul_px (-233069689/5000000000) (233069689/5000000000) pt155.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4947173551/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1249690161/1250000000) := sin_encl2 _ (3419/2048) (iadd (4947173551/5000000000) (1249690161/1250000000) (imul_nn (9940475513/10000000000) (9951392877/10000000000) pt155.2 hd4.1 (by norm_num)) (imul_nx (-46128411/10000000000) (46128411/10000000000) pt155.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-362728343/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2070217/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4947173551/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1249690161/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-76254269/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-199544379/10000000000) := imul_px (-76254269/1250000000) (-199544379/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (3814791103/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2101720729/5000000000) := imul_nn (3814791103/10000000000) (2101720729/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (270064533/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (918078013/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-389454263/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-653405129/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp97 rp98 h1 h2
  have hx5r : (45633466089825872729/1920000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (275052939235139791/11520000000000000) := imul_nn (45633466089825872729/1920000000000000000) (275052939235139791/11520000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2578325/524288) (2635371/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (10183/2048) (28523/524288) (by norm_num) hx5
  have hc5r : (509772341/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (96701519/312500000) := cos_encl2 _ (10183/2048) (isub (509772341/2500000000) (96701519/312500000) (imul_nn (51297367/200000000) (1284334811/5000000000) pt156.1 hd5.1 (by norm_num)) (imul_nx (-262889493/5000000000) (262889493/5000000000) pt156.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4902105921/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9510421547/10000000000) := sin_encl2 _ (10183/2048) (iadd (-4902105921/5000000000) (-9510421547/10000000000) (imul_py (-2416116931/2500000000) (-1930033133/2000000000) pt156.2 hd5.1 (by norm_num)) (imul_px (-69872059/5000000000) (69872059/5000000000) pt156.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (509772341/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (96701519/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4902105921/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9510421547/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (8429547/125000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1131689307/10000000000) := imul_nn (8429547/125000000) (1131689307/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-896389237/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-49144821/156250000) := imul_px (-896389237/2500000000) (-49144821/156250000) hp5 hs5 (by norm_num)
  have hS5 : (607246413/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2967845333/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-3740049789/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-287944453/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp100 rp101 h1 h2
  have hx6r : (152408852211928139381/5760000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (612423386582453401/23040000000000000) := imul_nn (152408852211928139381/5760000000000000000) (612423386582453401/23040000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (173949/131072) (189827/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (1421/1024) (7939/131072) (by norm_num) hx6
  have hc6r : (1221883571/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (19330951/80000000) := cos_encl2 _ (1421/1024) (isub (1221883571/10000000000) (19330951/80000000) (imul_nn (363491247/2000000000) (1820796211/10000000000) pt157.1 hd6.1 (by norm_num)) (imul_px (-74446583/1250000000) (74446583/1250000000) pt157.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1940903171/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1242890387/1250000000) := sin_encl2 _ (1421/1024) (iadd (1940903171/2000000000) (1242890387/1250000000) (imul_nn (9814801051/10000000000) (98328379/100000000) pt157.2 hd6.1 (by norm_num)) (imul_px (-27571299/2500000000) (27571299/2500000000) pt157.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1221883571/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (19330951/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1940903171/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1242890387/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (71298541/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (394265611/5000000000) := imul_nn (71298541/2000000000) (394265611/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (2831357419/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1622364673/5000000000) := imul_nn (2831357419/10000000000) (1622364673/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1570985531/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (751275311/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4648742159/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1257079857/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp103 rp104 h1 h2
  have hx7r : (165521063188714532119/5760000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (277130037061421053/9600000000000000) := imul_nn (165521063188714532119/5760000000000000000) (277130037061421053/9600000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3778597/1048576) (3916763/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (7515/2048) (69083/1048576) (by norm_num) hx7
  have hc7r : (-897079621/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8288385661/10000000000) := cos_encl2 _ (7515/2048) (isub (-897079621/1000000000) (-8288385661/10000000000) (imul_py (-4319482677/5000000000) (-8620216517/10000000000) pt158.1 hd7.1 (by norm_num)) (imul_nx (-41478857/1250000000) (41478857/1250000000) pt158.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-2802925669/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4456603953/10000000000) := sin_encl2 _ (7515/2048) (iadd (-2802925669/5000000000) (-4456603953/10000000000) (imul_py (-5036693123/10000000000) (-628220271/1250000000) pt158.2 hd7.1 (by norm_num)) (imul_nx (-113831643/2000000000) (113831643/2000000000) pt158.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-897079621/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-8288385661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-2802925669/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4456603953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-332318819/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2175027779/10000000000) := imul_px (-332318819/1250000000) (-2175027779/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1661328473/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-146187053/1250000000) := imul_px (-1661328473/10000000000) (-146187053/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (-1087565021/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (197668597/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-788758829/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1841828069/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp106 rp107 h1 h2
  have hx8r : (176879376976748997961/5760000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (3553765594732362443/115200000000000000) := imul_nn (176879376976748997961/5760000000000000000) (3553765594732362443/115200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5845907/1048576) (5993581/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5781/1024) (73837/1048576) (by norm_num) hx8
  have hc8r : (7595674699/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4227008381/5000000000) := cos_encl2 _ (5781/1024) (isub (7595674699/10000000000) (4227008381/5000000000) (imul_nn (8014885631/10000000000) (803480583/1000000000) pt159.1 hd8.1 (by norm_num)) (imul_nx (-104802733/2500000000) (104802733/2500000000) pt159.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1629773029/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2686383713/5000000000) := sin_encl2 _ (5781/1024) (iadd (-1629773029/2500000000) (-2686383713/5000000000) (imul_py (-744163701/1250000000) (-2969274967/5000000000) pt159.2 hd8.1 (by norm_num)) (imul_px (-141445627/2500000000) (141445627/2500000000) pt159.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (7595674699/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (4227008381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1629773029/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2686383713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (454602431/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2304793699/10000000000) := imul_nn (454602431/2500000000) (2304793699/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-177728089/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1286244201/10000000000) := imul_px (-177728089/1000000000) (-1286244201/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (730844703/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (155445699/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4043675761/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-4969900339/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp109 rp110 h1 h2
  have hx9r : (46724529943179148081/1440000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (3755056802669122699/115200000000000000) := imul_nn (46724529943179148081/1440000000000000000) (3755056802669122699/115200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (540887/524288) (618793/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (2265/2048) (38953/524288) (by norm_num) hx9
  have hc9r : (3806283251/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1286731813/2500000000) := cos_encl2 _ (2265/2048) (isub (3806283251/10000000000) (1286731813/2500000000) (imul_nn (4470418957/10000000000) (2241395773/5000000000) pt160.1 hd9.1 (by norm_num)) (imul_px (-332067853/5000000000) (332067853/5000000000) pt160.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (21453017/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9271993923/10000000000) := sin_encl2 _ (2265/2048) (iadd (21453017/25000000) (9271993923/10000000000) (imul_nn (4457132273/5000000000) (8938936177/10000000000) pt160.2 hd9.1 (by norm_num)) (imul_px (-166528873/5000000000) (166528873/5000000000) pt160.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3806283251/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1286731813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (21453017/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (9271993923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (84034787/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (130360721/1000000000) := imul_nn (84034787/1000000000) (130360721/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (1894551293/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2348398867/10000000000) := imul_nn (1894551293/10000000000) (2348398867/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1571192573/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1037949937/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-6192800229/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-81921921/312500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp112 rp113 h1 h2
  have hx10r : (19586019059508692971/576000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (655852987321391507/19200000000000000) := imul_nn (19586019059508692971/576000000000000000) (655852987321391507/19200000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (2713269/1048576) (2876747/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (5459/2048) (81739/1048576) (by norm_num) hx10
  have hc10r : (-288915457/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4251900563/5000000000) := cos_encl2 _ (5459/2048) (isub (-288915457/312500000) (-4251900563/5000000000) (imul_py (-88880501/100000000) (-177220913/200000000) pt161.1 hd10.1 (by norm_num)) (imul_px (-89311131/2500000000) (89311131/2500000000) pt161.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1938043431/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5275700301/10000000000) := sin_encl2 _ (5459/2048) (iadd (1938043431/5000000000) (5275700301/10000000000) (imul_nn (913786313/2000000000) (2291427799/5000000000) pt161.2 hd10.1 (by norm_num)) (imul_nx (-692844703/10000000000) (692844703/10000000000) pt161.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-288915457/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4251900563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1938043431/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5275700301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1096203011/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-10914223/62500000) := imul_px (-1096203011/5000000000) (-10914223/62500000) hp10 hc10 (by norm_num)
  have hi10 : (795963607/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (625533181/5000000000) := imul_nn (795963607/10000000000) (625533181/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (-621213449/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (688694801/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-2698418311/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-137043511/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp115 rp116 h1 h2
  have hx11r : (101983684899711266737/2880000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (455333669023771163/12800000000000000) := imul_nn (101983684899711266737/2880000000000000000) (455333669023771163/12800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (261821/65536) (272451/65536) hx11r (by norm_num)
  have hd11 := dtrig _ (2087/512) (5315/65536) (by norm_num) hx11
  have hc11r : (-1648475051/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2634849367/5000000000) := cos_encl2 _ (2087/512) (isub (-1648475051/2500000000) (-2634849367/5000000000) (imul_py (-5941569319/10000000000) (-5922029619/10000000000) pt162.1 hd11.1 (by norm_num)) (imul_nx (-130466177/2000000000) (130466177/2000000000) pt162.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-8525355437/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7535175211/10000000000) := sin_encl2 _ (2087/512) (iadd (-8525355437/10000000000) (-7535175211/10000000000) (imul_py (-8043491409/10000000000) (-8017039239/10000000000) pt162.2 hd11.1 (by norm_num)) (imul_nx (-120466007/2500000000) (120466007/2500000000) pt162.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1648475051/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2634849367/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-8525355437/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-7535175211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-58929427/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-126688733/1250000000) := imul_px (-58929427/400000000) (-126688733/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (-952384581/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-14492241/100000000) := imul_px (-952384581/5000000000) (-14492241/100000000) hp11 hs11 (by norm_num)
  have hS11 : (-523612281/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2429964141/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-912700723/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-281965921/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_nx (-911236553/10000000000) (392709211/5000000000) hM hS11 (by norm_num)
  have e2 := imul_px (-54159914431/5000000000) (-5204926911/1250000000) hT hI11 (by norm_num)
  have e3 := icmul (-648223697/400000000) (-1393576063/1250000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-1567958223/125000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-5200260537/1000000000) := iadd (-1567958223/125000000) (-5200260537/1000000000) (iadd (-21846213083/2000000000) (-20426998433/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-31071298203/10000000000) (1802434339/500000000) hT hS11 (by norm_num)
  have f2 := imul_nx (881143503/10000000000) (2738102169/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (-10476230391/5000000000) (-159414651/100000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (-2233491909/1250000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (56120004059/10000000000) := isub (-2233491909/1250000000) (56120004059/10000000000) (isub (-8452350093/2500000000) (35167543277/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (39590229/1250000000) (552463379/10000000000) hM hr11 (by norm_num)
  have u2 := imul_px (-14128691397/5000000000) (-21401467217/10000000000) hT hi11 (by norm_num)
  have hY := iadd (-13970330481/5000000000) (-10424501919/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-21855553547/10000000000) (-14967042107/10000000000) hT hr11 (by norm_num)
  have v2 := imul_nx (452882531/10000000000) (178572109/2500000000) hM hi11 (by norm_num)
  have hYI := isub (-22569841983/10000000000) (-7709962319/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-440674195843/2000000000) (-6821106071/31250000) hm hsq (by norm_num)
  have hwi := imul_nn (7383767361/2000000000) (55631510417/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (221224265163/10000000000) (10144014787/312500000) hw hr11 (by norm_num)
  have g2 := imul_px (-2649129637/2500000000) (-1337591701/2500000000) hwi hi11 (by norm_num)
  have hZ := iadd (42125549323/2000000000) (15962905319/500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-8195832581/10000000000) (-1870880263/5000000000) hwi hr11 (by norm_num)
  have g4 := imul_nx (63265992363/2000000000) (209845654683/5000000000) hw hi11 (by norm_num)
  have hZI := isub (-427887141947/10000000000) (-320071722341/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-56708245587/5000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-3561365287/1000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-13399542211/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (16245034819/2500000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3561365287/1000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (3561365287/1000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 11 σ t (5/8) (11/16) (8545/576) (3748433/16777216) (3561365287/1000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

end RB2_H1_c1
end EM

#print axioms EM.RB2_H1_c1.tile0
#print axioms EM.RB2_H1_c1.tile1
#print axioms EM.RB2_H1_c1.tile2
#print axioms EM.RB2_H1_c1.tile3
#print axioms EM.RB2_H1_c1.tile4
#print axioms EM.RB2_H1_c1.tile5
#print axioms EM.RB2_H1_c1.tile6
#print axioms EM.RB2_H1_c1.tile7
