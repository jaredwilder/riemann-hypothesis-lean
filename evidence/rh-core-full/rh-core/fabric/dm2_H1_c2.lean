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
namespace RB2_H1_c2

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

theorem pt0 : ((-839452383/1250000000) ≤ Real.cos (8143/2048) ∧ Real.cos (8143/2048) ≤ (-6715619063/10000000000)) ∧ ((-7409484503/10000000000) ≤ Real.sin (8143/2048) ∧ Real.sin (8143/2048) ≤ (-3704742251/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 12 16 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 11 16 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4255437183/5000000000) ≤ Real.cos (3783/1024) ∧ Real.cos (3783/1024) ≤ (-1702174873/2000000000)) ∧ ((-5250239761/10000000000) ≤ Real.sin (3783/1024) ∧ Real.sin (3783/1024) ≤ (-65627997/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 12 16 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 11 16 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-492386997/5000000000) ≤ Real.cos (3419/2048) ∧ Real.cos (3419/2048) ≤ (-984773993/10000000000)) ∧ ((2487848219/2500000000) ≤ Real.sin (3419/2048) ∧ Real.sin (3419/2048) ≤ (9951392877/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 12 16 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 11 16 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((2568669621/10000000000) ≤ Real.cos (10183/2048) ∧ Real.cos (10183/2048) ≤ (1284334811/5000000000)) ∧ ((-2416116931/2500000000) ≤ Real.sin (10183/2048) ∧ Real.sin (10183/2048) ≤ (-9664467723/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 12 16 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 11 16 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((182079621/1000000000) ≤ Real.cos (1421/1024) ∧ Real.cos (1421/1024) ≤ (1820796211/10000000000)) ∧ ((9832837899/10000000000) ≤ Real.sin (1421/1024) ∧ Real.sin (1421/1024) ≤ (98328379/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 12 16 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 11 16 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4319482677/5000000000) ≤ Real.cos (7515/2048) ∧ Real.cos (7515/2048) ≤ (-8638965353/10000000000)) ∧ ((-5036693123/10000000000) ≤ Real.sin (7515/2048) ∧ Real.sin (7515/2048) ≤ (-2518346561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 12 16 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 11 16 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((8034805829/10000000000) ≤ Real.cos (5781/1024) ∧ Real.cos (5781/1024) ≤ (803480583/1000000000)) ∧ ((-744163701/1250000000) ≤ Real.sin (5781/1024) ∧ Real.sin (5781/1024) ≤ (-5953309607/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 12 16 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 11 16 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((896558309/2000000000) ≤ Real.cos (2265/2048) ∧ Real.cos (2265/2048) ≤ (2241395773/5000000000)) ∧ ((558683511/625000000) ≤ Real.sin (2265/2048) ∧ Real.sin (2265/2048) ≤ (8938936177/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 12 16 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 11 16 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-6451033333/10000000000) ≤ Real.cos (8215/2048) ∧ Real.cos (8215/2048) ≤ (-1612758333/2500000000)) ∧ ((-1528190681/2000000000) ≤ Real.sin (8215/2048) ∧ Real.sin (8215/2048) ≤ (-1910238351/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 9 16 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 8 16 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4102796787/5000000000) ≤ Real.cos (15/4) ∧ Real.cos (15/4) ≤ (-8205593573/10000000000)) ∧ ((-1428903297/2500000000) ≤ Real.sin (15/4) ∧ Real.sin (15/4) ≤ (-5715613187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 9 16 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 8 16 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1681471623/10000000000) ≤ Real.cos (3563/2048) ∧ Real.cos (3563/2048) ≤ (-840735811/5000000000)) ∧ ((4928809521/5000000000) ≤ Real.sin (3563/2048) ∧ Real.sin (3563/2048) ≤ (9857619043/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 9 16 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 8 16 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((13075511/39062500) ≤ Real.cos (5175/1024) ∧ Real.cos (5175/1024) ≤ (3347330817/10000000000)) ∧ ((-9423129863/10000000000) ≤ Real.sin (5175/1024) ∧ Real.sin (5175/1024) ≤ (-4711564931/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 9 16 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 8 16 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((460748923/5000000000) ≤ Real.cos (757/512) ∧ Real.cos (757/512) ≤ (921497847/10000000000)) ∧ ((9957451567/10000000000) ≤ Real.sin (757/512) ∧ Real.sin (757/512) ≤ (622340723/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 9 16 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 8 16 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-1620199901/2000000000) ≤ Real.cos (7717/2048) ∧ Real.cos (7717/2048) ≤ (-506312469/625000000)) ∧ ((-2931458981/5000000000) ≤ Real.sin (7717/2048) ∧ Real.sin (7717/2048) ≤ (-5862917961/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 9 16 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 8 16 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((8616883727/10000000000) ≤ Real.cos (5889/1024) ∧ Real.cos (5889/1024) ≤ (538555233/625000000)) ∧ ((-5074378271/10000000000) ≤ Real.sin (5889/1024) ∧ Real.sin (5889/1024) ≤ (-507437827/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 9 16 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 8 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((432742481/1250000000) ≤ Real.cos (2493/2048) ∧ Real.cos (2493/2048) ≤ (3461939849/10000000000)) ∧ ((4690814761/5000000000) ≤ Real.sin (2493/2048) ∧ Real.sin (2493/2048) ≤ (9381629523/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 9 16 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 8 16 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9359481147/10000000000) ≤ Real.cos (5697/2048) ∧ Real.cos (5697/2048) ≤ (-4679740573/5000000000)) ∧ ((352137937/1000000000) ≤ Real.sin (5697/2048) ∧ Real.sin (5697/2048) ≤ (3521379371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 9 16 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 8 16 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-2463211003/5000000000) ≤ Real.cos (2149/512) ∧ Real.cos (2149/512) ≤ (-985284401/2000000000)) ∧ ((-8702319589/10000000000) ≤ Real.sin (2149/512) ∧ Real.sin (2149/512) ≤ (-2175579897/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 9 16 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 8 16 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((7013981013/10000000000) ≤ Real.cos (11243/2048) ∧ Real.cos (11243/2048) ≤ (3506990507/5000000000)) ∧ ((-7127697409/10000000000) ≤ Real.sin (11243/2048) ∧ Real.sin (11243/2048) ≤ (-6960642/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 9 16 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 8 16 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1254038627/2000000000) ≤ Real.cos (8263/2048) ∧ Real.cos (8263/2048) ≤ (-3135096567/5000000000)) ∧ ((-7790037103/10000000000) ≤ Real.sin (8263/2048) ∧ Real.sin (8263/2048) ≤ (-3895018551/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-3993945041/5000000000) ≤ Real.cos (1939/512) ∧ Real.cos (1939/512) ≤ (-7987890081/10000000000)) ∧ ((-3008056351/5000000000) ≤ Real.sin (1939/512) ∧ Real.sin (1939/512) ≤ (-6016112701/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-428306267/2000000000) ≤ Real.cos (3659/2048) ∧ Real.cos (3659/2048) ≤ (-1070765667/5000000000)) ∧ ((9768001/10000000) ≤ Real.sin (3659/2048) ∧ Real.sin (3659/2048) ≤ (9768001001/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((19264459/50000000) ≤ Real.cos (10461/2048) ∧ Real.cos (10461/2048) ≤ (3852891801/10000000000)) ∧ ((-9227958863/10000000000) ≤ Real.sin (10461/2048) ∧ Real.sin (10461/2048) ≤ (-4613979431/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((19830313/625000000) ≤ Real.cos (197/128) ∧ Real.cos (197/128) ≤ (317285009/10000000000)) ∧ ((9994965243/10000000000) ≤ Real.sin (197/128) ∧ Real.sin (197/128) ≤ (2498741311/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((-3850165041/5000000000) ≤ Real.cos (7851/2048) ∧ Real.cos (7851/2048) ≤ (-7700330081/10000000000)) ∧ ((-6380040489/10000000000) ≤ Real.sin (7851/2048) ∧ Real.sin (7851/2048) ≤ (-797505061/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((279752829/312500000) ≤ Real.cos (5961/1024) ∧ Real.cos (5961/1024) ≤ (8952090529/10000000000)) ∧ ((-2228232213/5000000000) ≤ Real.sin (5961/1024) ∧ Real.sin (5961/1024) ≤ (-178258577/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((2756755563/10000000000) ≤ Real.cos (2645/2048) ∧ Real.cos (2645/2048) ≤ (689188891/2500000000)) ∧ ((2403126853/2500000000) ≤ Real.sin (2645/2048) ∧ Real.sin (2645/2048) ≤ (9612507413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((-9605760797/10000000000) ≤ Real.cos (5857/2048) ∧ Real.cos (5857/2048) ≤ (-2401440199/2500000000)) ∧ ((2780172571/10000000000) ≤ Real.sin (5857/2048) ∧ Real.sin (5857/2048) ≤ (695043143/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((-525707027/1250000000) ≤ Real.cos (4381/1024) ∧ Real.cos (4381/1024) ≤ (-841131243/2000000000)) ∧ ((-453631061/500000000) ≤ Real.sin (4381/1024) ∧ Real.sin (4381/1024) ≤ (-9072621219/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-795131251/1250000000) ≤ Real.cos (8239/2048) ∧ Real.cos (8239/2048) ≤ (-6361050007/10000000000)) ∧ ((-1543205013/2000000000) ≤ Real.sin (8239/2048) ∧ Real.sin (8239/2048) ≤ (-964503133/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp68 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt70 : ((-8098135787/10000000000) ≤ Real.cos (3859/1024) ∧ Real.cos (3859/1024) ≤ (-4049067893/5000000000)) ∧ ((-5866872829/10000000000) ≤ Real.sin (3859/1024) ∧ Real.sin (3859/1024) ≤ (-1466718207/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp71 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt73 : ((-1912026609/10000000000) ≤ Real.cos (3611/2048) ∧ Real.cos (3611/2048) ≤ (-119501663/625000000)) ∧ ((9815505807/10000000000) ≤ Real.sin (3611/2048) ∧ Real.sin (3611/2048) ≤ (613469113/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp74 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt76 : ((1801855563/5000000000) ≤ Real.cos (5203/1024) ∧ Real.cos (5203/1024) ≤ (3603711127/10000000000)) ∧ ((-1865618033/2000000000) ≤ Real.sin (5203/1024) ∧ Real.sin (5203/1024) ≤ (-2332022541/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp77 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt79 : ((309837683/5000000000) ≤ Real.cos (1545/1024) ∧ Real.cos (1545/1024) ≤ (619675367/10000000000)) ∧ ((4990390827/5000000000) ≤ Real.sin (1545/1024) ∧ Real.sin (1545/1024) ≤ (1996156331/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp80 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt82 : ((-7904894567/10000000000) ≤ Real.cos (973/256) ∧ Real.cos (973/256) ≤ (-3952447283/5000000000)) ∧ ((-6124756477/10000000000) ≤ Real.sin (973/256) ∧ Real.sin (973/256) ≤ (-1531189119/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp83 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt85 : ((878991857/1000000000) ≤ Real.cos (5925/1024) ∧ Real.cos (5925/1024) ≤ (8789918571/10000000000)) ∧ ((-2384183903/5000000000) ≤ Real.sin (5925/1024) ∧ Real.sin (5925/1024) ≤ (-953673561/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp86 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 10 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 9 16 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt88 : ((622297977/2000000000) ≤ Real.cos (2569/2048) ∧ Real.cos (2569/2048) ≤ (1555744943/5000000000)) ∧ ((1900722291/2000000000) ≤ Real.sin (2569/2048) ∧ Real.sin (2569/2048) ≤ (148493929/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 10 16 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 9 16 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((-118623253/125000000) ≤ Real.cos (5777/2048) ∧ Real.cos (5777/2048) ≤ (-9489860239/10000000000)) ∧ ((3153181351/10000000000) ≤ Real.sin (5777/2048) ∧ Real.sin (5777/2048) ≤ (394147669/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp92 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 10 16 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 9 16 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt94 : ((-228489573/500000000) ≤ Real.cos (8679/2048) ∧ Real.cos (8679/2048) ≤ (-4569791459/10000000000)) ∧ ((-1778954817/2000000000) ≤ Real.sin (8679/2048) ∧ Real.sin (8679/2048) ≤ (-2223693521/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp95 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 10 16 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 9 16 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt97 : ((-2996253297/5000000000) ≤ Real.cos (8335/2048) ∧ Real.cos (8335/2048) ≤ (-5992506593/10000000000)) ∧ ((-500350911/625000000) ≤ Real.sin (8335/2048) ∧ Real.sin (8335/2048) ≤ (-320224583/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-1910202431/2500000000) ≤ Real.cos (3935/1024) ∧ Real.cos (3935/1024) ≤ (-7640809723/10000000000)) ∧ ((-6451203513/10000000000) ≤ Real.sin (3935/1024) ∧ Real.sin (3935/1024) ≤ (-806400439/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-704450497/2500000000) ≤ Real.cos (1901/1024) ∧ Real.cos (1901/1024) ≤ (-2817801987/10000000000)) ∧ ((4797394917/5000000000) ≤ Real.sin (1901/1024) ∧ Real.sin (1901/1024) ≤ (1918957967/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((4591731003/10000000000) ≤ Real.cos (2657/512) ∧ Real.cos (2657/512) ≤ (1147932751/2500000000)) ∧ ((-8883468151/10000000000) ≤ Real.sin (2657/512) ∧ Real.sin (2657/512) ≤ (-177669363/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-73815139/1250000000) ≤ Real.cos (1669/1024) ∧ Real.cos (1669/1024) ≤ (-590521111/10000000000)) ∧ ((4991274507/5000000000) ≤ Real.sin (1669/1024) ∧ Real.sin (1669/1024) ≤ (1996509803/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-7034642857/10000000000) ≤ Real.cos (8053/2048) ∧ Real.cos (8053/2048) ≤ (-879330357/1250000000)) ∧ ((-1776826523/2500000000) ≤ Real.sin (8053/2048) ∧ Real.sin (8053/2048) ≤ (-7107306091/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((4685746751/5000000000) ≤ Real.cos (6069/1024) ∧ Real.cos (6069/1024) ≤ (9371493503/10000000000)) ∧ ((-3489284961/10000000000) ≤ Real.sin (6069/1024) ∧ Real.sin (6069/1024) ≤ (-21808031/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((334351281/2000000000) ≤ Real.cos (2873/2048) ∧ Real.cos (2873/2048) ≤ (835878203/5000000000)) ∧ ((9859271297/10000000000) ≤ Real.sin (2873/2048) ∧ Real.sin (2873/2048) ≤ (4929635649/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((-4932067011/5000000000) ≤ Real.cos (381/128) ∧ Real.cos (381/128) ≤ (-9864134021/10000000000)) ∧ ((1642820749/10000000000) ≤ Real.sin (381/128) ∧ Real.sin (381/128) ≤ (6571283/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((-614851597/2000000000) ≤ Real.cos (9011/2048) ∧ Real.cos (9011/2048) ≤ (-48035281/156250000)) ∧ ((-2378930141/2500000000) ≤ Real.sin (9011/2048) ∧ Real.sin (9011/2048) ≤ (-9515720563/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((8345514153/10000000000) ≤ Real.cos (11673/2048) ∧ Real.cos (11673/2048) ≤ (4172757077/5000000000)) ∧ ((-2754650319/5000000000) ≤ Real.sin (11673/2048) ∧ Real.sin (11673/2048) ≤ (-5509300637/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((4093030531/5000000000) ≤ Real.cos (1253/2048) ∧ Real.cos (1253/2048) ≤ (8186061063/10000000000)) ∧ ((4487151/7812500) ≤ Real.sin (1253/2048) ∧ Real.sin (1253/2048) ≤ (5743553281/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 9 16 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 8 16 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-1474144723/10000000000) ≤ Real.cos (55/32) ∧ Real.cos (55/32) ≤ (-737072361/5000000000)) ∧ ((9890748067/10000000000) ≤ Real.sin (55/32) ∧ Real.sin (55/32) ≤ (2472687017/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 9 16 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 8 16 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 11 16 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 10 16 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 11 16 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 10 16 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 11 16 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 10 16 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 11 16 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 10 16 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 11 16 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 10 16 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 11 16 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 10 16 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 11 16 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 10 16 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 11 16 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 10 16 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (85061/5760) ≤ t) (h4 : t ≤ (8545/576)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (85061/5760) ≤ t ∧ t ≤ (8545/576) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (3275544018085016103/320000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (592294265789232653/57600000000000000) := imul_nn (3275544018085016103/320000000000000000) (592294265789232653/57600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4144439/1048576) (4193993/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8143/2048) (24777/1048576) (by norm_num) hx2
  have hc2r : (-6890699171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6538664161/10000000000) := cos_encl2 _ (8143/2048) (isub (-6890699171/10000000000) (-6538664161/10000000000) (imul_py (-839452383/1250000000) (-1678436067/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-175080107/10000000000) (175080107/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7568169133/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7248731371/10000000000) := sin_encl2 _ (8143/2048) (iadd (-7568169133/10000000000) (-7248731371/10000000000) (imul_py (-7409484503/10000000000) (-7407416001/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-15868463/1000000000) (15868463/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-6890699171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6538664161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7568169133/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7248731371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-267414711/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3887912067/10000000000) := imul_px (-267414711/625000000) (-3887912067/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1174824041/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2155060229/5000000000) := imul_px (-1174824041/2500000000) (-2155060229/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (357585289/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6112087933/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1174824041/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2155060229/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (46724529943159413929/2880000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1877528401335319291/115200000000000000) := imul_nn (46724529943159413929/2880000000000000000) (1877528401335319291/115200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (3834695/1048576) (3912889/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (3783/1024) (39097/1048576) (by norm_num) hx3
  have hc3r : (-8706633781/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2077299727/2500000000) := cos_encl2 _ (3783/1024) (isub (-8706633781/10000000000) (-2077299727/2500000000) (imul_py (-4255437183/5000000000) (-8504958323/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-39151883/2000000000) (39151883/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-5567574561/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232313859/2500000000) := sin_encl2 _ (3783/1024) (iadd (-5567574561/10000000000) (-1232313859/2500000000) (imul_py (-5250239761/10000000000) (-1311647559/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-793337/25000000) (793337/25000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8706633781/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2077299727/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-5567574561/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1232313859/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-818200163/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-364517243/1000000000) := imul_px (-818200163/2000000000) (-364517243/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2616045723/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-135151311/625000000) := imul_px (-2616045723/10000000000) (-135151311/625000000) hp3 hs3 (by norm_num)
  have hS3 : (1630363809/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2466915503/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-7315341887/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-3236270717/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19653264108523281073/960000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (118458853157770651/5760000000000000) := imul_nn (19653264108523281073/960000000000000000) (118458853157770651/5760000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1701411/1048576) (1799645/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3419/2048) (49117/1048576) (by norm_num) hx4
  have hc4r : (-362728343/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2070217/40000000) := cos_encl2 _ (3419/2048) (isub (-362728343/2500000000) (-2070217/40000000) (imul_py (-492386997/5000000000) (-245923407/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-233069689/5000000000) (233069689/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4947173551/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1249690161/1250000000) := sin_encl2 _ (3419/2048) (iadd (4947173551/5000000000) (1249690161/1250000000) (imul_nn (9940475513/10000000000) (9951392877/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-46128411/10000000000) (46128411/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-362728343/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2070217/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4947173551/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1249690161/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-279701917/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-182982979/10000000000) := imul_px (-279701917/5000000000) (-182982979/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (3498178431/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3854573157/10000000000) := imul_nn (3498178431/10000000000) (3854573157/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (42838399/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (570983131/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-59643179/156250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2617968277/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45633466089825872729/1920000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (275052939235139791/11520000000000000) := imul_nn (45633466089825872729/1920000000000000000) (275052939235139791/11520000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2578325/524288) (2635371/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (10183/2048) (28523/524288) (by norm_num) hx5
  have hc5r : (509772341/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (96701519/312500000) := cos_encl2 _ (10183/2048) (isub (509772341/2500000000) (96701519/312500000) (imul_nn (51297367/200000000) (1284334811/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-262889493/5000000000) (262889493/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4902105921/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9510421547/10000000000) := sin_encl2 _ (10183/2048) (iadd (-4902105921/5000000000) (-9510421547/10000000000) (imul_py (-2416116931/2500000000) (-1930033133/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-69872059/5000000000) (69872059/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (509772341/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (96701519/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4902105921/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9510421547/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (304914803/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1023391087/10000000000) := imul_nn (304914803/5000000000) (1023391087/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-648486647/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-284427781/1000000000) := imul_px (-648486647/2000000000) (-284427781/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (1680789581/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3307323611/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7059596691/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5462246087/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (152408852211928139381/5760000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (612423386582453401/23040000000000000) := imul_nn (152408852211928139381/5760000000000000000) (612423386582453401/23040000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (173949/131072) (189827/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (1421/1024) (7939/131072) (by norm_num) hx6
  have hc6r : (1221883571/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (19330951/80000000) := cos_encl2 _ (1421/1024) (isub (1221883571/10000000000) (19330951/80000000) (imul_nn (363491247/2000000000) (1820796211/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-74446583/1250000000) (74446583/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1940903171/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1242890387/1250000000) := sin_encl2 _ (1421/1024) (iadd (1940903171/2000000000) (1242890387/1250000000) (imul_nn (9814801051/10000000000) (98328379/100000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-27571299/2500000000) (27571299/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1221883571/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (19330951/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1940903171/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1242890387/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (159362497/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (88124063/1250000000) := imul_nn (159362497/5000000000) (88124063/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (316424559/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1450487821/5000000000) := imul_nn (316424559/1250000000) (1450487821/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (79980583/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (802463223/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4528200219/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-512254089/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (165521063188714532119/5760000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (277130037061421053/9600000000000000) := imul_nn (165521063188714532119/5760000000000000000) (277130037061421053/9600000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3778597/1048576) (3916763/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (7515/2048) (69083/1048576) (by norm_num) hx7
  have hc7r : (-897079621/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8288385661/10000000000) := cos_encl2 _ (7515/2048) (isub (-897079621/1000000000) (-8288385661/10000000000) (imul_py (-4319482677/5000000000) (-8620216517/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-41478857/1250000000) (41478857/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-2802925669/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4456603953/10000000000) := sin_encl2 _ (7515/2048) (iadd (-2802925669/5000000000) (-4456603953/10000000000) (imul_py (-5036693123/10000000000) (-628220271/1250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-113831643/2000000000) (113831643/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-897079621/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-8288385661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-2802925669/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4456603953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-94164311/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-962977521/5000000000) := imul_px (-94164311/400000000) (-962977521/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-294216431/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1035571847/10000000000) := imul_px (-294216431/2000000000) (-1035571847/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (-886483/25000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2086361073/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-2999641187/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-899210573/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (176879376976748997961/5760000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (3553765594732362443/115200000000000000) := imul_nn (176879376976748997961/5760000000000000000) (3553765594732362443/115200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5845907/1048576) (5993581/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5781/1024) (73837/1048576) (by norm_num) hx8
  have hc8r : (7595674699/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4227008381/5000000000) := cos_encl2 _ (5781/1024) (isub (7595674699/10000000000) (4227008381/5000000000) (imul_nn (8014885631/10000000000) (803480583/1000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-104802733/2500000000) (104802733/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1629773029/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2686383713/5000000000) := sin_encl2 _ (5781/1024) (iadd (-1629773029/2500000000) (-2686383713/5000000000) (imul_py (-744163701/1250000000) (-2969274967/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-141445627/2500000000) (141445627/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (7595674699/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (4227008381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1629773029/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2686383713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1596792911/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1011949961/5000000000) := imul_nn (1596792911/10000000000) (1011949961/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-78033853/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1129484513/10000000000) := imul_px (-78033853/500000000) (-1129484513/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1242199711/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (822052199/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-3779979717/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-945265361/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (46724529943179148081/1440000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (3755056802669122699/115200000000000000) := imul_nn (46724529943179148081/1440000000000000000) (3755056802669122699/115200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (540887/524288) (618793/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (2265/2048) (38953/524288) (by norm_num) hx9
  have hc9r : (3806283251/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1286731813/2500000000) := cos_encl2 _ (2265/2048) (isub (3806283251/10000000000) (1286731813/2500000000) (imul_nn (4470418957/10000000000) (2241395773/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-332067853/5000000000) (332067853/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (21453017/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9271993923/10000000000) := sin_encl2 _ (2265/2048) (iadd (21453017/25000000) (9271993923/10000000000) (imul_nn (4457132273/5000000000) (8938936177/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-166528873/5000000000) (166528873/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3806283251/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1286731813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (21453017/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (9271993923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (146503787/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1136335609/10000000000) := imul_nn (146503787/2000000000) (1136335609/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (13211621/80000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2047065431/10000000000) := imul_nn (13211621/80000000) (2047065431/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (987359323/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1311649151/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5908506809/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1339630687/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-1639561439/10000000000) (-493679661/10000000000) hM hS9 (by norm_num)
  have e2 := imul_px (-3506124353/400000000) (-3956608537/1000000000) hT hI9 (by norm_num)
  have e3 := icmul (1318534083/2000000000) (10227020481/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-82699999849/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (-596654891/200000000) := iadd (-82699999849/10000000000) (-596654891/200000000) (iadd (-11161583783/1250000000) (-40059765031/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (29161726171/10000000000) (9729203121/1250000000) hT hS9 (by norm_num)
  have f2 := imul_nx (669815343/10000000000) (923204189/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (118904589/80000000) (18423588879/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (4445864457/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (973449/156250) := isub (4445864457/5000000000) (973449/156250) (isub (27315317793/10000000000) (617310477/80000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-177552439/5000000000) (-183129733/10000000000) hM hr9 (by norm_num)
  have u2 := imul_nn (24387883981/10000000000) (30368357827/10000000000) hT hi9 (by norm_num)
  have hY := iadd (24032779103/10000000000) (15092614047/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (10817498807/10000000000) (2107202209/1250000000) hT hr9 (by norm_num)
  have v2 := imul_py (-159926987/2500000000) (-103215789/2500000000) hM hi9 (by norm_num)
  have hYI := isub (11230361963/10000000000) (874866281/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-440627320843/2000000000) (-54562989193/250000000) hm hsq (by norm_num)
  have hwi := imul_nn (6922281901/1250000000) (74175347223/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-250350257487/10000000000) (-19984211367/1250000000) hw hr9 (by norm_num)
  have g2 := imul_nn (9145456493/10000000000) (7592089457/5000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-120602400497/5000000000) (-72344756011/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1014140513/2500000000) (2107202209/2500000000) hwi hr9 (by norm_num)
  have g4 := imul_py (-225498239113/5000000000) (-180216383461/5000000000) hw hi9 (by norm_num)
  have hZI := isub (182244664487/5000000000) (229712643531/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-100025991683/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (-10797212951/2500000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1758983649/5000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (60939492863/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10797212951/2500000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_neg (d := (10797212951/2500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (1758983649/5000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (11/16) (3/4) (8545/576) (14469/65536) (10797212951/2500000000) (1758983649/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (8545/576) ≤ t) (h4 : t ≤ (171289/11520)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (8545/576) ≤ t ∧ t ≤ (171289/11520) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (65810473976408607/6400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (59364243705542347513/5760000000000000000) := imul_nn (65810473976408607/6400000000000000) (59364243705542347513/5760000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4193625/1048576) (4218535/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8215/2048) (12455/1048576) (by norm_num) hx2
  have hc2r : (-3270896341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6359818903/10000000000) := cos_encl2 _ (8215/2048) (isub (-3270896341/5000000000) (-6359818903/10000000000) (imul_py (-6451033333/10000000000) (-1612644563/2500000000) pt24.1 hd2.1 (by norm_num)) (imul_nx (-90759349/10000000000) (90759349/10000000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7717578867/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7563788921/10000000000) := sin_encl2 _ (8215/2048) (iadd (-7717578867/10000000000) (-7563788921/10000000000) (imul_py (-1528190681/2000000000) (-7640414383/10000000000) pt24.2 hd2.1 (by norm_num)) (imul_nx (-38312731/5000000000) (38312731/5000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3270896341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6359818903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7717578867/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7563788921/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2312873529/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1076602227/2500000000) := imul_px (-2312873529/5000000000) (-1076602227/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-2728576819/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1280412559/2500000000) := imul_px (-2728576819/5000000000) (-1280412559/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (2687126471/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1423397773/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-2728576819/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1280412559/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (938764200666103601/57600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (188180200313824169711/11520000000000000000) := imul_nn (938764200666103601/57600000000000000) (188180200313824169711/11520000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (3912531/1048576) (3951789/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (15/4) (19629/1048576) (by norm_num) hx3
  have hc3r : (-1662517597/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4048580717/5000000000) := cos_encl2 _ (15/4) (isub (-1662517597/2000000000) (-4048580717/5000000000) (imul_py (-4102796787/5000000000) (-1640831169/2000000000) pt27.1 hd3.1 (by norm_num)) (imul_nx (-106994411/10000000000) (106994411/10000000000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2934609609/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2780502853/5000000000) := sin_encl2 _ (15/4) (iadd (-2934609609/5000000000) (-2780502853/5000000000) (imul_py (-1428903297/2500000000) (-714326467/1250000000) pt27.2 hd3.1 (by norm_num)) (imul_nx (-15360603/1000000000) (15360603/1000000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1662517597/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4048580717/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2934609609/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2780502853/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-599909539/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2182337897/5000000000) := imul_px (-599909539/1250000000) (-2182337897/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-677719257/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2997592081/10000000000) := imul_px (-677719257/2000000000) (-2997592081/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (57497663/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (664457649/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-8845749923/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-8119242317/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (394862843858716537/19200000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (11872848741100864271/576000000000000000) := imul_nn (394862843858716537/19200000000000000) (11872848741100864271/576000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1799581/1048576) (1848931/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3563/2048) (24675/1048576) (by norm_num) hx4
  have hc4r : (-382688053/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1449037421/10000000000) := cos_encl2 _ (3563/2048) (isub (-382688053/2000000000) (-1449037421/10000000000) (imul_py (-1681471623/10000000000) (-1681006063/10000000000) pt30.1 hd4.1 (by norm_num)) (imul_px (-115984321/5000000000) (115984321/5000000000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4907660731/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9897187289/10000000000) := sin_encl2 _ (3563/2048) (iadd (4907660731/5000000000) (9897187289/10000000000) (imul_nn (2463722427/2500000000) (9857619043/10000000000) pt30.2 hd4.1 (by norm_num)) (imul_nx (-19784123/5000000000) (19784123/5000000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-382688053/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1449037421/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4907660731/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9897187289/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-956720361/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-5315091/80000000) := imul_px (-956720361/10000000000) (-5315091/80000000) hp4 hc4 (by norm_num)
  have hi4 : (4500343297/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (197943793/400000000) := imul_nn (4500343297/10000000000) (197943793/400000000) hp4 hs4 (by norm_num)
  have hS4 : (-381743731/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (664528923/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2172703313/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-792661873/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (916843130782760801/38400000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (27567901058307700211/1152000000000000000) := imul_nn (916843130782760801/38400000000000000) (27567901058307700211/1152000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (5270671/1048576) (5327729/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5175/1024) (28529/1048576) (by norm_num) hx5
  have hc5r : (123588531/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3603709441/10000000000) := cos_encl2 _ (5175/1024) (isub (123588531/400000000) (3603709441/10000000000) (imul_nn (3346091899/10000000000) (3347330817/10000000000) pt33.1 hd5.1 (by norm_num)) (imul_nx (-1001479/39062500) (1001479/39062500) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9514201947/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9328570083/10000000000) := sin_encl2 _ (5175/1024) (iadd (-9514201947/10000000000) (-9328570083/10000000000) (imul_py (-9423129863/10000000000) (-9419642167/10000000000) pt33.2 hd5.1 (by norm_num)) (imul_px (-22768021/2500000000) (22768021/2500000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (123588531/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3603709441/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9514201947/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9328570083/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (624765977/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (805814241/5000000000) := imul_nn (624765977/5000000000) (805814241/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-66482533/156250000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-3772630457/10000000000) := imul_px (-66482533/156250000) (-3772630457/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (867788223/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (455231481/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-4300144369/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-6943277949/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (3062116932909149789/115200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (61381737544951352021/2304000000000000000) := imul_nn (3062116932909149789/115200000000000000) (61381737544951352021/2304000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (379619/262144) (395549/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (757/512) (7965/262144) (by norm_num) hx6
  have hc6r : (618524643/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (122404569/1000000000) := cos_encl2 _ (757/512) (isub (618524643/10000000000) (122404569/1000000000) (imul_nn (460536243/5000000000) (921497847/10000000000) pt36.1 hd6.1 (by norm_num)) (imul_px (-302547843/10000000000) (302547843/10000000000) pt36.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (24812141/25000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4992725209/5000000000) := sin_encl2 _ (757/512) (iadd (24812141/25000000) (4992725209/5000000000) (imul_nn (39811421/40000000) (622340723/625000000) pt36.2 hd6.1 (by norm_num)) (imul_px (-559977/200000000) (559977/200000000) pt36.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (618524643/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (122404569/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (24812141/25000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4992725209/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (112879939/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (19988589/400000000) := imul_nn (112879939/5000000000) (19988589/400000000) hp6 hc6 (by norm_num)
  have hi6 : (3622546651/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2038272201/5000000000) := imul_nn (3622546651/10000000000) (2038272201/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1093548101/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (277587213/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4977742087/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2866733547/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7r : (3325560444733933711/115200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27776083626807343913/960000000000000000) := imul_nn (3325560444733933711/115200000000000000) (27776083626807343913/960000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1958199/524288) (1992905/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (7717/2048) (17353/524288) (by norm_num) hx7
  have hc7r : (-8295051659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7902510059/10000000000) := cos_encl2 _ (7717/2048) (isub (-8295051659/10000000000) (-7902510059/10000000000) (imul_py (-1620199901/2000000000) (-8096562213/10000000000) pt39.1 hd7.1 (by norm_num)) (imul_nx (-97026077/5000000000) (97026077/5000000000) pt39.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-6131046633/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5591577899/10000000000) := sin_encl2 _ (7717/2048) (iadd (-6131046633/10000000000) (-5591577899/10000000000) (imul_py (-2931458981/5000000000) (-585970657/1000000000) pt39.2 hd7.1 (by norm_num)) (imul_nx (-268128671/10000000000) (268128671/10000000000) pt39.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-8295051659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-7902510059/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-6131046633/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5591577899/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1567618007/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-165301677/625000000) := imul_px (-1567618007/5000000000) (-165301677/625000000) hp7 hc7 (by norm_num)
  have hi7 : (-1158659343/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1871399739/10000000000) := imul_px (-1158659343/5000000000) (-1871399739/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (-2041687913/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (65522649/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7295060773/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-2369066643/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp43 rp44 h1 h2
  have hx8r : (3553765594729241809/115200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (356185462232950047103/11520000000000000000) := imul_nn (3553765594729241809/115200000000000000) (356185462232950047103/11520000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5993463/1048576) (6067209/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5889/1024) (36873/1048576) (by norm_num) hx8
  have hc8r : (8433116391/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8795323393/10000000000) := cos_encl2 _ (5889/1024) (isub (8433116391/10000000000) (8795323393/10000000000) (imul_nn (1076444507/1250000000) (538555233/625000000) pt42.1 hd8.1 (by norm_num)) (imul_nx (-35687933/2000000000) (35687933/2000000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5377389549/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4768229591/10000000000) := sin_encl2 _ (5889/1024) (iadd (-5377389549/10000000000) (-4768229591/10000000000) (imul_py (-5074378271/10000000000) (-5071240869/10000000000) pt42.2 hd8.1 (by norm_num)) (imul_px (-151505639/5000000000) (151505639/5000000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (8433116391/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (8795323393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5377389549/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4768229591/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2618181767/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (621923533/2000000000) := imul_nn (2618181767/10000000000) (621923533/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1901195077/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1480365169/10000000000) := imul_px (-1901195077/10000000000) (-1480365169/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (288246927/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3240662963/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-183925117/200000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1243699691/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp46 rp47 h1 h2
  have hx9r : (938764200666500089/28800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (376360400627496406079/11520000000000000000) := imul_nn (938764200666500089/28800000000000000) (376360400627496406079/11520000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (1237371/1048576) (1315461/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2493/2048) (39045/1048576) (by norm_num) hx9
  have hc9r : (1555101717/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3811276211/10000000000) := cos_encl2 _ (2493/2048) (isub (1555101717/5000000000) (3811276211/10000000000) (imul_nn (864884949/2500000000) (3461939849/10000000000) pt45.1 hd9.1 (by norm_num)) (imul_px (-174668181/5000000000) (174668181/5000000000) pt45.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (1155777001/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1902107811/2000000000) := sin_encl2 _ (2493/2048) (iadd (1155777001/1250000000) (1902107811/2000000000) (imul_nn (468756277/500000000) (9381629523/10000000000) pt45.2 hd9.1 (by norm_num)) (imul_px (-32227383/2500000000) (32227383/2500000000) pt45.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1555101717/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3811276211/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (1155777001/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1902107811/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (451852961/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (127042601/1000000000) := imul_nn (451852961/5000000000) (127042601/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (134329801/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (3170181197/10000000000) := imul_nn (134329801/500000000) (3170181197/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (46256243/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4511088973/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-650965983/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1524158629/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp49 rp50 h1 h2
  have hx10r : (393511792392522499/11520000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65734582999001655847/1920000000000000000) := imul_nn (393511792392522499/11520000000000000) (65734582999001655847/1920000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (718965/262144) (739467/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (5697/2048) (10251/262144) (by norm_num) hx10
  have hc10r : (-1187147849/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9214623433/10000000000) := cos_encl2 _ (5697/2048) (isub (-1187147849/1250000000) (-9214623433/10000000000) (imul_py (-9359481147/10000000000) (-4676162539/5000000000) pt48.1 hd10.1 (by norm_num)) (imul_px (-27540329/2000000000) (27540329/2000000000) pt48.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3152689523/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3887376843/10000000000) := sin_encl2 _ (5697/2048) (iadd (3152689523/10000000000) (3887376843/10000000000) (imul_nn (703737399/2000000000) (3521379371/10000000000) pt48.2 hd10.1 (by norm_num)) (imul_nx (-11437421/312500000) (11437421/312500000) pt48.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-1187147849/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9214623433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3152689523/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3887376843/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-3003274293/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2523349051/10000000000) := imul_px (-3003274293/10000000000) (-2523349051/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (107917271/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (614648533/5000000000) := imul_nn (107917271/1250000000) (614648533/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (-1523074517/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (993869961/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-2823160831/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-56844381/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp52 rp53 h1 h2
  have hx11r : (2049001510605407353/57600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (45637009264723662223/1280000000000000000) := imul_nn (2049001510605407353/57600000000000000) (45637009264723662223/1280000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (4358445/1048576) (4443859/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2149/512) (42707/1048576) (by norm_num) hx11
  have hc11r : (-5280855031/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-913580593/2000000000) := cos_encl2 _ (2149/512) (isub (-5280855031/10000000000) (-913580593/2000000000) (imul_py (-2463211003/5000000000) (-492233599/1000000000) pt51.1 hd11.1 (by norm_num)) (imul_nx (-14177321/400000000) (14177321/400000000) pt51.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-2225741427/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4247227847/5000000000) := sin_encl2 _ (2149/512) (iadd (-2225741427/2500000000) (-4247227847/5000000000) (imul_py (-8702319589/10000000000) (-8695101813/10000000000) pt51.2 hd11.1 (by norm_num)) (imul_nx (-200646119/10000000000) (200646119/10000000000) pt51.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5280855031/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-913580593/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-2225741427/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4247227847/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-318447669/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1185586577/10000000000) := imul_px (-318447669/2000000000) (-1185586577/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-2684346247/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-551178119/2500000000) := imul_px (-2684346247/10000000000) (-551178119/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (-1557656431/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (160430669/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-8330667909/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1005933167/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp55 rp56 h1 h2
  have hx12r : (4246705464486090667/115200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (425637175135689693077/11520000000000000000) := imul_nn (4246705464486090667/115200000000000000) (425637175135689693077/11520000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2856185/524288) (2900231/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (11243/2048) (22023/524288) (by norm_num) hx12
  have hc12r : (6708390277/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3656691893/5000000000) := cos_encl2 _ (11243/2048) (isub (6708390277/10000000000) (3656691893/5000000000) (imul_nn (7007793049/10000000000) (3506990507/5000000000) pt54.1 hd12.1 (by norm_num)) (imul_nx (-74850693/2500000000) (74850693/2500000000) pt54.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-3711161731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6826783067/10000000000) := sin_encl2 _ (11243/2048) (iadd (-3711161731/5000000000) (-6826783067/10000000000) (imul_py (-7127697409/10000000000) (-44508807/62500000) pt54.2 hd12.1 (by norm_num)) (imul_px (-294626053/10000000000) (294626053/10000000000) pt54.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (6708390277/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (3656691893/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-3711161731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-6826783067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (1657977483/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (2111193319/10000000000) := imul_nn (1657977483/10000000000) (2111193319/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-1071320757/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-10545239/62500000) := imul_px (-1071320757/5000000000) (-10545239/62500000) hp12 hs12 (by norm_num)
  have hS12 : (-1457335379/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (364168333/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-10473309423/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1427742727/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_nx (-364168333/2500000000) (72866769/1000000000) hM hS12 (by norm_num)
  have e2 := imul_px (-1245807429/80000000) (-16944530003/2000000000) hT hI12 (by norm_num)
  have e3 := icmul (4973932449/2500000000) (6333579957/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-137286872161/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-58659662497/10000000000) := iadd (-137286872161/10000000000) (-58659662497/10000000000) (iadd (-157182601957/10000000000) (-3359759293/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-10834440961/5000000000) (21659038053/5000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (624637443/2500000000) (654581839/1250000000) hM hI12 (by norm_num)
  have f3 := icmul (-3213962271/1250000000) (-31635717/15625000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-3329338877/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (33265612251/5000000000) := isub (-3329338877/5000000000) (33265612251/5000000000) (isub (-13452768317/5000000000) (20409763167/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-52779833/500000000) (-181341287/2500000000) hM hr12 (by norm_num)
  have u2 := imul_px (-6371717401/2000000000) (-25030296459/10000000000) hT hi12 (by norm_num)
  have hY := iadd (-6582836733/2000000000) (-25755661607/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (24596211097/10000000000) (15695494463/5000000000) hT hr12 (by norm_num)
  have v2 := imul_nx (73816673/1000000000) (1071320757/10000000000) hM hi12 (by norm_num)
  have hYI := isub (1176244517/500000000) (7663205549/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2213635579503/10000000000) (-1101490177107/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (18586046007/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-93468252923/2000000000) (-365249182277/10000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-248895211/625000000) (0) hwi hi12 (by norm_num)
  have hZ := iadd (-471323587991/10000000000) (-365249182277/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (245242101/625000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (371695269559/10000000000) (59287843619/1250000000) hw hi12 (by norm_num)
  have hZI := isub (-59287843619/1250000000) (-367771395943/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-127682121831/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-22369511659/5000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-12639428971/5000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (10442962261/2000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (22369511659/5000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (22369511659/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 12 σ t (1/2) (9/16) (171289/11520) (151349/524288) (22369511659/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (171289/11520) ≤ t) (h4 : t ≤ (28613/1920)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (171289/11520) ≤ t ∧ t ≤ (28613/1920) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (6596027078376274947/640000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9916510138693571621/960000000000000000) := imul_nn (6596027078376274947/640000000000000000) (9916510138693571621/960000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2109117/524288) (2121539/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (8263/2048) (6211/524288) (by norm_num) hx2
  have hc2r : (-318123907/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6177468147/10000000000) := cos_encl2 _ (8263/2048) (isub (-318123907/500000000) (-6177468147/10000000000) (imul_py (-1254038627/2000000000) (-97964893/156250000) pt57.1 hd2.1 (by norm_num)) (imul_nx (-18457001/2000000000) (18457001/2000000000) pt57.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1966079303/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7715210363/10000000000) := sin_encl2 _ (8263/2048) (iadd (-1966079303/2500000000) (-7715210363/10000000000) (imul_py (-7790037103/10000000000) (-973686309/1250000000) pt57.2 hd2.1 (by norm_num)) (imul_nx (-74280109/10000000000) (74280109/10000000000) pt57.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-318123907/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6177468147/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1966079303/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7715210363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4498952499/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2091467089/5000000000) := imul_px (-4498952499/10000000000) (-2091467089/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-2780456671/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2612090937/5000000000) := imul_px (-2780456671/5000000000) (-2612090937/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (5501047501/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2908532911/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-2780456671/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2612090937/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (94090100156756126221/5760000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31434593415686068387/1920000000000000000) := imul_nn (94090100156756126221/5760000000000000000) (31434593415686068387/1920000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (123483/32768) (124709/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (1939/512) (613/32768) (by norm_num) hx3
  have hc3r : (-202510879/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7873947273/10000000000) := cos_encl2 _ (1939/512) (isub (-202510879/250000000) (-7873947273/10000000000) (imul_py (-3993945041/5000000000) (-7986492351/10000000000) pt58.1 hd3.1 (by norm_num)) (imul_nx (-56272539/5000000000) (56272539/5000000000) pt58.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-3082772181/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1173125667/2000000000) := sin_encl2 _ (1939/512) (iadd (-3082772181/5000000000) (-1173125667/2000000000) (imul_py (-3008056351/5000000000) (-1203011999/2000000000) pt58.2 hd3.1 (by norm_num)) (imul_nx (-7471583/500000000) (7471583/500000000) pt58.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-202510879/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7873947273/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-3082772181/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1173125667/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-935357957/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1061088733/2500000000) := imul_px (-935357957/2000000000) (-1061088733/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-444959967/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1580897591/5000000000) := imul_px (-444959967/1250000000) (-1580897591/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (206064429/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (157271089/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-4560296539/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-262061783/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (39576162470284199477/1920000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1983302027737443907/96000000000000000) := imul_nn (39576162470284199477/1920000000000000000) (1983302027737443907/96000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1848667/1048576) (1898149/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3659/2048) (24741/1048576) (by norm_num) hx4
  have hc4r : (-474401183/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-11940379/62500000) := cos_encl2 _ (3659/2048) (isub (-474401183/2000000000) (-11940379/62500000) (imul_py (-428306267/2000000000) (-107046761/500000000) pt59.1 hd4.1 (by norm_num)) (imul_px (-11523729/500000000) (11523729/500000000) pt59.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9714752867/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4909265063/5000000000) := sin_encl2 _ (3659/2048) (iadd (9714752867/10000000000) (4909265063/5000000000) (imul_nn (1220660249/1250000000) (9768001001/10000000000) pt59.2 hd4.1 (by norm_num)) (imul_nx (-404233/80000000) (404233/80000000) pt59.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-474401183/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-11940379/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9714752867/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4909265063/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1186003241/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-437974893/5000000000) := imul_px (-1186003241/10000000000) (-437974893/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (556779051/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2454633117/5000000000) := imul_nn (556779051/1250000000) (2454633117/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (-14469821/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (43547569/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-466636067/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1738355411/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (91893003527588247421/3840000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4605084698850236887/192000000000000000) := imul_nn (91893003527588247421/3840000000000000000) (4605084698850236887/192000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (5327349/1048576) (5384715/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (10461/2048) (28683/1048576) (by norm_num) hx5
  have hc5r : (1799513261/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4105315607/10000000000) := cos_encl2 _ (10461/2048) (isub (1799513261/5000000000) (4105315607/10000000000) (imul_nn (481431291/1250000000) (3852891801/10000000000) pt60.1 hd5.1 (by norm_num)) (imul_nx (-126211903/5000000000) (126211903/5000000000) pt60.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-583334487/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4559556751/5000000000) := sin_encl2 _ (10461/2048) (iadd (-583334487/625000000) (-4559556751/5000000000) (imul_py (-9227958863/10000000000) (-9224506431/10000000000) pt60.2 hd5.1 (by norm_num)) (imul_px (-105392929/10000000000) (105392929/10000000000) pt60.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1799513261/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4105315607/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-583334487/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4559556751/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1455506787/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (917976833/5000000000) := imul_nn (1455506787/10000000000) (917976833/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-521750429/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-3687922697/10000000000) := imul_px (-521750429/1250000000) (-3687922697/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (546880631/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (253271477/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-4420182051/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-7164633519/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (306908687724444328969/11520000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10253522738609560657/384000000000000000) := imul_nn (306908687724444328969/11520000000000000000) (10253522738609560657/384000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (790959/524288) (822865/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (197/128) (15953/524288) (by norm_num) hx6
  have hc6r : (3252999/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (31070557/500000000) := cos_encl2 _ (197/128) (isub (3252999/2500000000) (31070557/500000000) (imul_nn (317138127/10000000000) (317285009/10000000000) pt61.1 hd6.1 (by norm_num)) (imul_px (-304126131/10000000000) (304126131/10000000000) pt61.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9980683951/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10004619571/10000000000) := sin_encl2 _ (197/128) (iadd (9980683951/10000000000) (10004619571/10000000000) (imul_nn (4995169139/5000000000) (2498741311/2500000000) pt61.2 hd6.1 (by norm_num)) (imul_px (-9654327/10000000000) (9654327/10000000000) pt61.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3252999/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (31070557/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9980683951/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (10004619571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (148417/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (253690119/10000000000) := imul_nn (148417/312500000) (253690119/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3642923561/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2042185089/5000000000) := imul_nn (3642923561/10000000000) (2042185089/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (549255303/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2786404889/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5197440541/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3080263341/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7r : (333313003521375524531/11520000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (4639860591245430421/160000000000000000) := imul_nn (333313003521375524531/11520000000000000000) (4639860591245430421/160000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3985217/1048576) (4054207/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (7851/2048) (34495/1048576) (by norm_num) hx7
  have hc7r : (-3955107123/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-374313961/500000000) := cos_encl2 _ (7851/2048) (isub (-3955107123/5000000000) (-374313961/500000000) (imul_py (-3850165041/5000000000) (-962020423/1250000000) pt62.1 hd7.1 (by norm_num)) (imul_nx (-52471041/2500000000) (52471041/2500000000) pt62.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-3316679107/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6123270483/10000000000) := sin_encl2 _ (7851/2048) (iadd (-3316679107/5000000000) (-6123270483/10000000000) (imul_py (-6380040489/10000000000) (-398536763/625000000) pt62.2 hd7.1 (by norm_num)) (imul_nx (-10132709/400000000) (10132709/400000000) pt62.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3955107123/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-374313961/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-3316679107/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6123270483/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-2989781089/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2505521917/10000000000) := imul_px (-2989781089/10000000000) (-2505521917/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-2507174689/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1024673803/5000000000) := imul_px (-2507174689/10000000000) (-1024673803/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (-1891270483/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (70220743/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-770461523/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5129610947/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp43 rp44 h1 h2
  have hx8r : (356185462232637273389/11520000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59499060832110641651/1920000000000000000) := imul_nn (356185462232637273389/11520000000000000000) (59499060832110641651/1920000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5925/1024) (5997/1024) hx8r (by norm_num)
  have hd8 := dtrig _ (5961/1024) (9/256) (by norm_num) hx8
  have hc8r : (274683929/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108763107/10000000000) := cos_encl2 _ (5961/1024) (isub (274683929/312500000) (9108763107/10000000000) (imul_nn (4473279153/5000000000) (8952090529/10000000000) pt63.1 hd8.1 (by norm_num)) (imul_nx (-78336289/5000000000) (78336289/5000000000) pt63.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4771186359/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4138988481/10000000000) := sin_encl2 _ (5961/1024) (iadd (-4771186359/10000000000) (-4138988481/10000000000) (imul_py (-2228232213/5000000000) (-2226855207/5000000000) pt63.2 hd8.1 (by norm_num)) (imul_px (-314721933/10000000000) (314721933/10000000000) pt63.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (274683929/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (9108763107/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4771186359/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4138988481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2728945917/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (3220435383/10000000000) := imul_nn (2728945917/10000000000) (3220435383/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1686869797/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-642504127/5000000000) := imul_px (-1686869797/10000000000) (-642504127/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (418837717/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (700263671/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-9391485027/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-6414619201/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp46 rp47 h1 h2
  have hx9r : (94090100156795865269/2880000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62869186831346757043/1920000000000000000) := imul_nn (94090100156795865269/2880000000000000000) (62869186831346757043/1920000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (1315169/1048576) (1393311/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2645/2048) (39071/1048576) (by norm_num) hx9
  have hc9r : (1198335059/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (778731823/2500000000) := cos_encl2 _ (2645/2048) (isub (1198335059/5000000000) (778731823/2500000000) (imul_nn (1377420923/5000000000) (689188891/2500000000) pt64.1 hd9.1 (by norm_num)) (imul_px (-22385733/625000000) (22385733/625000000) pt64.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (2375778749/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2428806727/2500000000) := sin_encl2 _ (2645/2048) (iadd (2375778749/2500000000) (2428806727/2500000000) (imul_nn (9605834491/10000000000) (9612507413/10000000000) pt64.2 hd9.1 (by norm_num)) (imul_px (-20543899/2000000000) (20543899/2000000000) pt64.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1198335059/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (778731823/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (2375778749/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2428806727/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (348190243/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1038309593/10000000000) := imul_nn (348190243/5000000000) (1038309593/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (138062051/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1619205257/5000000000) := imul_nn (138062051/500000000) (1619205257/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (19175699/125000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1134906987/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-6630244007/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3176208687/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp49 rp50 h1 h2
  have hx10r : (39440749799369681879/1152000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (10980644544310693499/320000000000000000) := imul_nn (39440749799369681879/1152000000000000000) (10980644544310693499/320000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (92433/32768) (94991/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (5857/2048) (1279/32768) (by norm_num) hx10
  have hc10r : (-2428569111/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489927981/10000000000) := cos_encl2 _ (5857/2048) (isub (-2428569111/2500000000) (-9489927981/10000000000) (imul_py (-9605760797/10000000000) (-2399610907/2500000000) pt65.1 hd10.1 (by norm_num)) (imul_px (-108515647/10000000000) (108515647/10000000000) pt65.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2403122893/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3155104459/10000000000) := sin_encl2 _ (5857/2048) (iadd (2403122893/10000000000) (3155104459/10000000000) (imul_nn (138902739/500000000) (695043143/2500000000) pt65.2 hd10.1 (by norm_num)) (imul_nx (-374931887/10000000000) (374931887/10000000000) pt65.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-2428569111/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9489927981/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2403122893/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3155104459/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1535962683/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2537831/9765625) := imul_px (-1535962683/5000000000) (-2537831/9765625) hp10 hc10 (by norm_num)
  have hi10 : (329037747/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (997732099/10000000000) := imul_nn (329037747/5000000000) (997732099/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-768934723/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (485222251/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-5972168513/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-544619147/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp52 rp53 h1 h2
  have hx11r : (205366541691099836213/5760000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (22870325813535104073/640000000000000000) := imul_nn (205366541691099836213/5760000000000000000) (22870325813535104073/640000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (4443525/1048576) (4528763/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4381/1024) (42619/1048576) (by norm_num) hx11
  have hc11r : (-4574409691/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1916714447/5000000000) := cos_encl2 _ (4381/1024) (isub (-4574409691/10000000000) (-1916714447/5000000000) (imul_py (-525707027/1250000000) (-4202182369/10000000000) pt66.1 hd11.1 (by norm_num)) (imul_nx (-14750139/400000000) (14750139/400000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-9243558627/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2223547471/2500000000) := sin_encl2 _ (4381/1024) (iadd (-9243558627/10000000000) (-2223547471/2500000000) (imul_py (-453631061/500000000) (-9065127291/10000000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-170937407/10000000000) (170937407/10000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4574409691/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1916714447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-9243558627/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2223547471/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-55169479/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-124369483/1250000000) := imul_px (-55169479/400000000) (-124369483/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (-1393519459/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-2308462379/10000000000) := imul_px (-1393519459/5000000000) (-2308462379/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-2917106421/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (47296657/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-8759207431/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-4486938967/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_nx (-47296657/1000000000) (1458553211/10000000000) hM hS11 (by norm_num)
  have e2 := imul_px (-65267500579/5000000000) (-8339445407/1250000000) hT hI11 (by norm_num)
  have e3 := icmul (-606864269/400000000) (-1368064313/1250000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-146179574453/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-76201524549/10000000000) := iadd (-146179574453/10000000000) (-76201524549/10000000000) (iadd (-8187997983/625000000) (-13051402009/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8694496461/2000000000) (7048433577/5000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (981517899/5000000000) (1094900929/2500000000) hM hI11 (by norm_num)
  have f3 := icmul (-15328714049/5000000000) (-25393086169/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (-5614749963/2500000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (21395629727/5000000000) := isub (-5614749963/2500000000) (21395629727/5000000000) (isub (-47852086021/10000000000) (3033457839/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (43529319/1000000000) (86202311/1250000000) hM hr11 (by norm_num)
  have u2 := imul_px (-41534137793/10000000000) (-6864830077/2000000000) hT hi11 (by norm_num)
  have hY := iadd (-41098844603/10000000000) (-33634531897/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-20554222691/10000000000) (-1479383637/1000000000) hT hr11 (by norm_num)
  have v2 := imul_nx (100995229/1000000000) (1393519459/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-438954843/200000000) (-790189433/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-555922152371/2500000000) (-1106505289751/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (18628255209/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (55046196329/2500000000) (306699355109/10000000000) hw hr11 (by norm_num)
  have g2 := imul_px (-207670689/400000000) (0) hwi hi11 (by norm_num)
  have hZ := iadd (214993018091/10000000000) (306699355109/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2569277837/10000000000) (0) hwi hr11 (by norm_num)
  have g4 := imul_nx (51086516671/1000000000) (123950133923/2000000000) hw hi11 (by norm_num)
  have hZI := isub (-155579986863/2500000000) (-51086516671/1000000000) g3 g4 (by norm_num)
  have hPR2 : (-1596669669/125000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-13332155571/2500000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-19271650579/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (49894939873/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13332155571/2500000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (13332155571/2500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 11 σ t (1/2) (9/16) (28613/1920) (5058523/16777216) (13332155571/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (8545/576) ≤ t) (h4 : t ≤ (28613/1920)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (8545/576) ≤ t ∧ t ≤ (28613/1920) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp68 rp69 h1 h2
  have hx2r : (65810473976408607/6400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9916510138693571621/960000000000000000) := imul_nn (65810473976408607/6400000000000000) (9916510138693571621/960000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2096829/524288) (2121539/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (8239/2048) (12355/524288) (by norm_num) hx2
  have hc2r : (-1308576079/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6177453401/10000000000) := cos_encl2 _ (8239/2048) (isub (-1308576079/2000000000) (-6177453401/10000000000) (imul_py (-795131251/1250000000) (-1589820947/2500000000) pt67.1 hd2.1 (by norm_num)) (imul_nx (-181830387/10000000000) (181830387/10000000000) pt67.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7865925069/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-945497827/1250000000) := sin_encl2 _ (8239/2048) (iadd (-7865925069/10000000000) (-945497827/1250000000) (imul_py (-1543205013/2000000000) (-385694131/500000000) pt67.2 hd2.1 (by norm_num)) (imul_nx (-37475001/2500000000) (37475001/2500000000) pt67.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1308576079/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6177453401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7865925069/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-945497827/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-34612241/78125000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2002790989/5000000000) := imul_px (-34612241/78125000) (-2002790989/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-2663118653/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4904634723/10000000000) := imul_px (-2663118653/5000000000) (-4904634723/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (43512759/78125000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2997209011/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-2663118653/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4904634723/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp71 rp72 h1 h2
  have hx3r : (938764200666103601/57600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31434593415686068387/1920000000000000000) := imul_nn (938764200666103601/57600000000000000) (31434593415686068387/1920000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (122267/32768) (124709/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (3859/1024) (1221/32768) (by norm_num) hx3
  have hc3r : (-1663349397/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7873902643/10000000000) := cos_encl2 _ (3859/1024) (isub (-1663349397/2000000000) (-7873902643/10000000000) (imul_py (-8098135787/10000000000) (-8092513841/10000000000) pt70.1 hd3.1 (by norm_num)) (imul_nx (-109305599/5000000000) (109305599/5000000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1233725053/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-111220949/200000000) := sin_encl2 _ (3859/1024) (iadd (-1233725053/2000000000) (-111220949/200000000) (imul_py (-5866872829/10000000000) (-2931399943/5000000000) pt70.2 hd3.1 (by norm_num)) (imul_nx (-75438109/2500000000) (75438109/2500000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1663349397/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7873902643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1233725053/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-111220949/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2241521589/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-990670229/2500000000) := imul_px (-2241521589/5000000000) (-990670229/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-3325123809/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-279869559/1000000000) := imul_px (-3325123809/10000000000) (-279869559/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (543294987/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1015868553/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1730272223/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-7703330313/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp74 rp75 h1 h2
  have hx4r : (394862843858716537/19200000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1983302027737443907/96000000000000000) := imul_nn (394862843858716537/19200000000000000) (1983302027737443907/96000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1799581/1048576) (1898083/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3611/2048) (49251/1048576) (by norm_num) hx4
  have hc4r : (-2373055163/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-181111121/1250000000) := cos_encl2 _ (3611/2048) (isub (-2373055163/10000000000) (-181111121/1250000000) (imul_py (-1912026609/10000000000) (-954958761/5000000000) pt73.1 hd4.1 (by norm_num)) (imul_px (-230514277/5000000000) (230514277/5000000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9714871917/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9905312577/10000000000) := sin_encl2 _ (3611/2048) (iadd (9714871917/10000000000) (9905312577/10000000000) (imul_nn (4902339343/5000000000) (613469113/625000000) pt73.2 hd4.1 (by norm_num)) (imul_nx (-89806769/10000000000) (89806769/10000000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2373055163/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-181111121/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9714871917/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9905312577/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-21761019/200000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-304591281/5000000000) := imul_px (-21761019/200000000) (-304591281/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4084599097/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (908321469/2000000000) := imul_nn (4084599097/10000000000) (908321469/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (-91311/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (88909659/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2283381009/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-395215371/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp77 rp78 h1 h2
  have hx5r : (916843130782760801/38400000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4605084698850236887/192000000000000000) := imul_nn (916843130782760801/38400000000000000) (4605084698850236887/192000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (5270735/1048576) (5385009/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5203/1024) (57137/1048576) (by norm_num) hx5
  have hc5r : (1545036321/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (822399919/2000000000) := cos_encl2 _ (5203/1024) (isub (1545036321/5000000000) (822399919/2000000000) (imul_nn (359836111/1000000000) (3603711127/10000000000) pt76.1 hd5.1 (by norm_num)) (imul_nx (-127072117/2500000000) (127072117/2500000000) pt76.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9524456707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9117875279/10000000000) := sin_encl2 _ (5203/1024) (iadd (-9524456707/10000000000) (-9117875279/10000000000) (imul_py (-1865618033/2000000000) (-9314241821/10000000000) pt76.2 hd5.1 (by norm_num)) (imul_px (-98183271/5000000000) (98183271/5000000000) pt76.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1545036321/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (822399919/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9524456707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9117875279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (45203521/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (831481471/5000000000) := imul_nn (45203521/400000000) (831481471/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1925926569/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-166727499/500000000) := imul_px (-1925926569/5000000000) (-166727499/500000000) hp5 hs5 (by norm_num)
  have hS5 : (1128627049/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1542758743/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-2104653789/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1624068237/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp80 rp81 h1 h2
  have hx6r : (3062116932909149789/115200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10253522738609560657/384000000000000000) := imul_nn (3062116932909149789/115200000000000000) (10253522738609560657/384000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (379619/262144) (411421/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (1545/1024) (15901/262144) (by norm_num) hx6
  have hc6r : (6563047/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1225084643/10000000000) := cos_encl2 _ (1545/1024) (isub (6563047/5000000000) (1225084643/10000000000) (imul_nn (61853537/1000000000) (619675367/10000000000) pt79.1 hd6.1 (by norm_num)) (imul_px (-151352319/2500000000) (151352319/2500000000) pt79.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9924832387/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2003673923/2000000000) := sin_encl2 _ (1545/1024) (iadd (9924832387/10000000000) (2003673923/2000000000) (imul_nn (9962420347/10000000000) (1996156331/2000000000) pt79.2 hd6.1 (by norm_num)) (imul_px (-939699/250000000) (939699/250000000) pt79.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (6563047/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1225084643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9924832387/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2003673923/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (4283421/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (447153059/10000000000) := imul_nn (4283421/10000000000) (447153059/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3238757599/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3656681717/10000000000) := imul_nn (3238757599/10000000000) (3656681717/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (113291047/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (706534109/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5179857557/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2839591231/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp83 rp84 h1 h2
  have hx7r : (3325560444733933711/115200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (4639860591245430421/160000000000000000) := imul_nn (3325560444733933711/115200000000000000) (4639860591245430421/160000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1958199/524288) (2027209/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (973/256) (34505/524288) (by norm_num) hx7
  have hc7r : (-8307983561/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3742343051/5000000000) := cos_encl2 _ (973/256) (isub (-8307983561/10000000000) (-3742343051/5000000000) (imul_py (-7904894567/10000000000) (-985971887/1250000000) pt82.1 hd7.1 (by norm_num)) (imul_nx (-201544497/5000000000) (201544497/5000000000) pt82.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-3322500907/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2795623439/5000000000) := sin_encl2 _ (973/256) (iadd (-3322500907/5000000000) (-2795623439/5000000000) (imul_py (-6124756477/10000000000) (-1222298443/2000000000) pt82.2 hd7.1 (by norm_num)) (imul_nx (-520245337/10000000000) (520245337/10000000000) pt82.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-8307983561/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3742343051/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-3322500907/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2795623439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-2780533939/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2218130463/10000000000) := imul_px (-2780533939/10000000000) (-2218130463/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-444792721/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-414249671/2500000000) := imul_px (-444792721/2000000000) (-414249671/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (-1647623469/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (657270041/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-3701910581/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-899317983/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp86 rp87 h1 h2
  have hx8r : (3553765594729241809/115200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59499060832110641651/1920000000000000000) := imul_nn (3553765594729241809/115200000000000000) (59499060832110641651/1920000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5993563/1048576) (6140837/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5925/1024) (73637/1048576) (by norm_num) hx8
  have hc8r : (4216691061/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9124780613/10000000000) := cos_encl2 _ (5925/1024) (isub (4216691061/5000000000) (9124780613/10000000000) (imul_nn (2192061041/2500000000) (8789918571/10000000000) pt85.1 hd8.1 (by norm_num)) (imul_nx (-167431021/5000000000) (167431021/5000000000) pt85.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5385646129/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2069665759/5000000000) := sin_encl2 _ (5925/1024) (iadd (-5385646129/10000000000) (-2069665759/5000000000) (imul_py (-2384183903/5000000000) (-4756609841/10000000000) pt85.2 hd8.1 (by norm_num)) (imul_px (-617278323/10000000000) (617278323/10000000000) pt85.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (4216691061/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (9124780613/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5385646129/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2069665759/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2299165623/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2832921551/10000000000) := imul_nn (2299165623/10000000000) (2832921551/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1672052583/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-112849253/1000000000) := imul_px (-1672052583/10000000000) (-112849253/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (325771077/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4147461633/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-1815174749/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1125016489/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp89 rp90 h1 h2
  have hx9r : (938764200666500089/28800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62869186831346757043/1920000000000000000) := imul_nn (938764200666500089/28800000000000000) (62869186831346757043/1920000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (1237371/1048576) (1393285/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2569/2048) (77957/1048576) (by norm_num) hx9
  have hc9r : (2396339279/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (152721659/400000000) := cos_encl2 _ (2569/2048) (isub (2396339279/10000000000) (152721659/400000000) (imul_nn (775722717/2500000000) (1555744943/5000000000) pt88.1 hd9.1 (by norm_num)) (imul_px (-706551589/10000000000) (706551589/10000000000) pt88.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (924602141/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2433734251/2500000000) := sin_encl2 _ (2569/2048) (iadd (924602141/1000000000) (2433734251/2500000000) (imul_nn (4738673479/5000000000) (148493929/156250000) pt88.2 hd9.1 (by norm_num)) (imul_px (-57831387/2500000000) (57831387/2500000000) pt88.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2396339279/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (152721659/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (924602141/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2433734251/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (30347053/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (277344417/2500000000) := imul_nn (30347053/500000000) (277344417/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (1170908913/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1414301257/5000000000) := imul_nn (1170908913/5000000000) (1414301257/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (629241607/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5256839301/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-6734055919/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2796479931/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp92 rp93 h1 h2
  have hx10r : (393511792392522499/11520000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (10980644544310693499/320000000000000000) := imul_nn (393511792392522499/11520000000000000) (10980644544310693499/320000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (2876251/1048576) (3039397/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (5777/2048) (81573/1048576) (by norm_num) hx10
  have hc10r : (-9735159067/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9215845483/10000000000) := cos_encl2 _ (5777/2048) (isub (-9735159067/10000000000) (-9215845483/10000000000) (imul_py (-118623253/125000000) (-946114431/1000000000) pt91.1 hd10.1 (by norm_num)) (imul_px (-245298827/10000000000) (245298827/10000000000) pt91.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2405385053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (972859063/2500000000) := sin_encl2 _ (5777/2048) (iadd (2405385053/10000000000) (972859063/2500000000) (imul_nn (3143639953/10000000000) (394147669/1250000000) pt91.2 hd10.1 (by norm_num)) (imul_nx (-7382549/100000000) (7382549/100000000) pt91.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-9735159067/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9215845483/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2405385053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (972859063/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-166618523/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2185419779/10000000000) := imul_px (-166618523/625000000) (-2185419779/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (4456299/78125000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1065639061/10000000000) := imul_nn (4456299/78125000) (1065639061/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-703706577/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1535709761/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-6163649647/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-173084087/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp95 rp96 h1 h2
  have hx11r : (2049001510605407353/57600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (22870325813535104073/640000000000000000) := imul_nn (2049001510605407353/57600000000000000) (22870325813535104073/640000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (4358533/1048576) (4528763/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (8679/2048) (85115/1048576) (by norm_num) hx11
  have hc11r : (-5291797969/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3832730019/10000000000) := cos_encl2 _ (8679/2048) (isub (-5291797969/10000000000) (-3832730019/10000000000) (imul_py (-228489573/500000000) (-284671033/625000000) pt94.1 hd11.1 (by norm_num)) (imul_nx (-722006509/10000000000) (722006509/10000000000) pt94.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-185314263/200000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4247265833/5000000000) := sin_encl2 _ (8679/2048) (iadd (-185314263/200000000) (-4247265833/5000000000) (imul_py (-1778954817/2000000000) (-8865470731/10000000000) pt94.2 hd11.1 (by norm_num)) (imul_nx (-74187813/2000000000) (74187813/2000000000) pt94.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5291797969/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3832730019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-185314263/200000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4247265833/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1373473101/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-214080699/2500000000) := imul_px (-1373473101/10000000000) (-214080699/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (-2404892977/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-1897879859/10000000000) := imul_px (-2404892977/10000000000) (-1897879859/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-556177251/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1107548363/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-267766957/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-3628720729/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_nx (-484552409/5000000000) (1216637737/10000000000) hM hS11 (by norm_num)
  have e2 := imul_px (-127693599011/10000000000) (-53832324009/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-15108204111/10000000000) (-2354887689/2500000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (-7188545397/500000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (-15508809257/2500000000) := iadd (-7188545397/500000000) (-15508809257/2500000000) (iadd (-128662703829/10000000000) (-411060049/78125000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-41442447091/10000000000) (33010709699/10000000000) hT hS11 (by norm_num)
  have f2 := imul_nx (1360770273/10000000000) (1874368699/5000000000) hM hI11 (by norm_num)
  have f3 := icmul (-26453822747/10000000000) (-20876678449/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (-607862651/250000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (58103762173/10000000000) := isub (-607862651/250000000) (58103762173/10000000000) (isub (-45191184489/10000000000) (15824969713/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (40140131/1250000000) (300447241/5000000000) hM hr11 (by norm_num)
  have u2 := imul_px (-358391681/100000000) (-5631035901/2000000000) hT hi11 (by norm_num)
  have hY := iadd (-8879511763/2500000000) (-27554285023/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10234162979/5000000000) (-2540721629/2000000000) hT hr11 (by norm_num)
  have v2 := imul_nx (711704947/10000000000) (526070339/5000000000) hM hi11 (by norm_num)
  have hYI := isub (-5380116659/2500000000) (-3353828273/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-555902621121/2500000000) (-1101451114607/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3708767361/2000000000) (37256510417/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (188639539623/10000000000) (61081383751/2000000000) hw hr11 (by norm_num)
  have g2 := imul_px (-358391681/400000000) (-1759698719/5000000000) hwi hi11 (by norm_num)
  have hZ := iadd (89839873799/5000000000) (301887521317/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-511708149/1000000000) (-793975509/5000000000) hwi hr11 (by norm_num)
  have g4 := imul_nx (418084377217/10000000000) (133688630943/2500000000) hw hi11 (by norm_num)
  have hZI := isub (-269935802631/5000000000) (-83934465647/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-6431627761/500000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (-1679567473/400000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-10848392949/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (8210582459/1250000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1679567473/400000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_neg (d := (1679567473/400000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 11 σ t (9/16) (5/8) (28613/1920) (4354485/16777216) (1679567473/400000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (28613/1920) ≤ t) (h4 : t ≤ (21557/1440)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28613/1920) ≤ t ∧ t ≤ (21557/1440) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (3305503379555844597/320000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (7471086885674949269/720000000000000000) := imul_nn (3305503379555844597/320000000000000000) (7471086885674949269/720000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4242877/1048576) (4292163/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8335/2048) (24643/1048576) (by norm_num) hx2
  have hc2r : (-3090324857/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1160541719/2000000000) := cos_encl2 _ (8335/2048) (isub (-3090324857/5000000000) (-1160541719/2000000000) (imul_py (-2996253297/5000000000) (-1198170343/2000000000) pt97.1 hd2.1 (by norm_num)) (imul_nx (-2351789/125000000) (2351789/125000000) pt97.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-15911029/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-786257149/1000000000) := sin_encl2 _ (8335/2048) (iadd (-15911029/19531250) (-786257149/1000000000) (imul_py (-500350911/625000000) (-4001701881/5000000000) pt97.2 hd2.1 (by norm_num)) (imul_nx (-8802017/625000000) (8802017/625000000) pt97.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3090324857/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1160541719/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-15911029/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-786257149/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1092595089/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1964587071/5000000000) := imul_px (-1092595089/2500000000) (-1964587071/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-5760409167/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4159347/7812500) := imul_px (-5760409167/10000000000) (-4159347/7812500) hp2 hs2 (by norm_num)
  have hS2 : (1407404911/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3035412929/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5760409167/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4159347/7812500) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (15717296707816982057/960000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (23682785106837611443/1440000000000000000) := imul_nn (15717296707816982057/960000000000000000) (23682785106837611443/1440000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1995197/524288) (2034243/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (3935/1024) (19523/524288) (by norm_num) hx3
  have hc3r : (-7881034269/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7395287779/10000000000) := cos_encl2 _ (3935/1024) (isub (-7881034269/10000000000) (-7395287779/10000000000) (imul_py (-1910202431/2500000000) (-1908878081/2500000000) pt98.1 hd3.1 (by norm_num)) (imul_nx (-48044909/2000000000) (48044909/2000000000) pt98.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-841965703/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-154055219/250000000) := sin_encl2 _ (3935/1024) (iadd (-841965703/1250000000) (-154055219/250000000) (imul_py (-6451203513/10000000000) (-6446730871/10000000000) pt98.2 hd3.1 (by norm_num)) (imul_nx (-284522111/10000000000) (284522111/10000000000) pt98.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7881034269/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7395287779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-841965703/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-154055219/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-910023717/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3986339389/10000000000) := imul_px (-910023717/2000000000) (-3986339389/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-3888874137/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-3321663231/10000000000) := imul_px (-3888874137/10000000000) (-3321663231/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1079501059/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2084486469/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1206160413/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-8645627391/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (6611006759116124209/320000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1494217377134032723/72000000000000000) := imul_nn (6611006759116124209/320000000000000000) (1494217377134032723/72000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (948659/524288) (997965/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1901/1024) (24653/524288) (by norm_num) hx4
  have hc4r : (-3268966909/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2363521907/10000000000) := cos_encl2 _ (1901/1024) (isub (-3268966909/10000000000) (-2363521907/10000000000) (imul_py (-704450497/2500000000) (-703671707/2500000000) pt99.1 hd4.1 (by norm_num)) (imul_px (-451164921/10000000000) (451164921/10000000000) pt99.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9451684217/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9727288143/10000000000) := sin_encl2 _ (1901/1024) (iadd (9451684217/10000000000) (9727288143/10000000000) (imul_nn (383367301/400000000) (1918957967/2000000000) pt99.2 hd4.1 (by norm_num)) (imul_nx (-33124577/2500000000) (33124577/2500000000) pt99.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-3268966909/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2363521907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9451684217/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9727288143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-326896769/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-541839613/5000000000) := imul_px (-326896769/2000000000) (-541839613/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4333614939/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (303977827/625000000) := imul_nn (4333614939/10000000000) (303977827/625000000) hp4 hs4 (by norm_num)
  have hS4 : (-277491393/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1000807243/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1063133673/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-3781982159/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (15350282329483402457/640000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (3469465307836107943/144000000000000000) := imul_nn (15350282329483402457/640000000000000000) (3469465307836107943/144000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (84131/16384) (85917/16384) hx5r (by norm_num)
  have hd5 := dtrig _ (2657/512) (893/16384) (by norm_num) hx5
  have hc5r : (820144511/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5075919057/10000000000) := cos_encl2 _ (2657/512) (isub (820144511/2000000000) (5075919057/10000000000) (imul_nn (286556913/625000000) (1147932751/2500000000) pt100.1 hd5.1 (by norm_num)) (imul_nx (-484188053/10000000000) (484188053/10000000000) pt100.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-913373767/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4310001721/5000000000) := sin_encl2 _ (2657/512) (iadd (-913373767/1000000000) (-4310001721/5000000000) (imul_py (-8883468151/10000000000) (-8870272961/10000000000) pt100.2 hd5.1 (by norm_num)) (imul_px (-250269519/10000000000) (250269519/10000000000) pt100.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (820144511/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (5075919057/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-913373767/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4310001721/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1658401091/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2270020893/10000000000) := imul_nn (1658401091/10000000000) (2270020893/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-4084733249/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-871518551/2500000000) := imul_px (-4084733249/10000000000) (-871518551/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (220683661/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (408853517/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-4700200807/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-7268056363/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (51267613692995613173/1920000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (7724991775633673473/288000000000000000) := imul_nn (51267613692995613173/1920000000000000000) (7724991775633673473/288000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (102835/65536) (110797/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (1669/1024) (3981/65536) (by norm_num) hx6
  have hc6r : (-1196913441/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (678429/400000000) := cos_encl2 _ (1669/1024) (isub (-1196913441/10000000000) (678429/400000000) (imul_py (-73815139/1250000000) (-147357901/2500000000) pt101.1 hd6.1 (by norm_num)) (imul_px (-606392329/10000000000) (606392329/10000000000) pt101.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9928259943/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5009210181/5000000000) := sin_encl2 _ (1669/1024) (iadd (9928259943/10000000000) (5009210181/5000000000) (imul_nn (996413129/1000000000) (1996509803/2000000000) pt101.2 hd6.1 (by norm_num)) (imul_nx (-35871347/10000000000) (35871347/10000000000) pt101.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1196913441/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (678429/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9928259943/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5009210181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-488638027/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (692419/1000000000) := imul_px (-488638027/10000000000) (692419/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (724757787/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (409000433/1000000000) := imul_nn (724757787/2000000000) (409000433/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (307390139/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1638876163/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5776612679/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3178052033/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7r : (55678327094892946327/1920000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3495665423600382469/120000000000000000) := imul_nn (55678327094892946327/1920000000000000000) (3495665423600382469/120000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2027099/524288) (2096037/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (8053/2048) (34469/524288) (by norm_num) hx7
  have hc7r : (-468869277/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-655217427/1000000000) := cos_encl2 _ (8053/2048) (isub (-468869277/625000000) (-655217427/1000000000) (imul_py (-7034642857/10000000000) (-1403887969/2000000000) pt102.1 hd7.1 (by norm_num)) (imul_nx (-18690623/400000000) (18690623/400000000) pt102.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-7569794467/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1657364417/2500000000) := sin_encl2 _ (8053/2048) (iadd (-7569794467/10000000000) (-1657364417/2500000000) (imul_py (-1776826523/2500000000) (-7091946043/10000000000) pt102.2 hd7.1 (by norm_num)) (imul_nx (-3699907/80000000) (3699907/80000000) pt102.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-468869277/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-655217427/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-7569794467/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1657364417/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-2835455939/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2192893927/10000000000) := imul_px (-2835455939/10000000000) (-2192893927/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1430557229/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2218759279/10000000000) := imul_px (-1430557229/5000000000) (-2218759279/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (-2220675661/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1084858399/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-8637727137/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-337300707/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp43 rp44 h1 h2
  have hx8r : (59499060832058394313/1920000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (44826521314011431939/1440000000000000000) := imul_nn (59499060832058394313/1920000000000000000) (44826521314011431939/1440000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1535207/262144) (1572121/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (6069/1024) (18457/262144) (by norm_num) hx8
  have hc8r : (9102591887/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1202145827/1250000000) := cos_encl2 _ (6069/1024) (isub (9102591887/10000000000) (1202145827/1250000000) (imul_nn (1869653/2000000) (9371493503/10000000000) pt103.1 hd8.1 (by norm_num)) (imul_nx (-245673113/10000000000) (245673113/10000000000) pt103.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2074555917/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2820809427/10000000000) := sin_encl2 _ (6069/1024) (iadd (-2074555917/5000000000) (-2820809427/10000000000) (imul_py (-3489284961/10000000000) (-34806363/100000000) pt103.2 hd8.1 (by norm_num)) (imul_px (-659826873/10000000000) (659826873/10000000000) pt103.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (9102591887/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (1202145827/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2074555917/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2820809427/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2826030023/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (85004581/250000000) := imul_nn (2826030023/10000000000) (85004581/250000000) hp8 hc8 (by norm_num)
  have hi8 : (-1466933151/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-875760687/10000000000) := imul_px (-1466933151/10000000000) (-875760687/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (302677181/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4485041639/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-157885317/156250000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-6272571999/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp46 rp47 h1 h2
  have hx9r : (15717296707823620273/480000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (47365570213656101827/1440000000000000000) := imul_nn (15717296707823620273/480000000000000000) (47365570213656101827/1440000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (174121/131072) (193623/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (2873/2048) (9751/131072) (by norm_num) hx9
  have hc9r : (466828689/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (150326829/625000000) := cos_encl2 _ (2873/2048) (isub (466828689/5000000000) (150326829/625000000) (imul_nn (416782559/2500000000) (835878203/5000000000) pt104.1 hd9.1 (by norm_num)) (imul_px (-366736429/5000000000) (366736429/5000000000) pt104.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (9707619199/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9983640323/10000000000) := sin_encl2 _ (2873/2048) (iadd (9707619199/10000000000) (9983640323/10000000000) (imul_nn (9601551/9765625) (4929635649/5000000000) pt104.2 hd9.1 (by norm_num)) (imul_px (-4974761/400000000) (4974761/400000000) pt104.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (466828689/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (150326829/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (9707619199/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (9983640323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (67821263/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (801743471/10000000000) := imul_nn (67821263/2500000000) (801743471/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (352582763/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (665576339/2000000000) := imul_nn (352582763/1250000000) (665576339/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (438319707/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (528678511/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-910499773/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-23005393/78125000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp49 rp50 h1 h2
  have hx10r : (6588386726581185643/192000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8272804474948646411/240000000000000000) := imul_nn (6588386726581185643/192000000000000000) (8272804474948646411/240000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (3039385/1048576) (3202919/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (381/128) (81767/1048576) (by norm_num) hx10
  have hc10r : (-4996119843/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706037749/10000000000) := cos_encl2 _ (381/128) (isub (-4996119843/5000000000) (-9706037749/10000000000) (imul_py (-4932067011/5000000000) (-9834143413/10000000000) pt105.1 hd10.1 (by norm_num)) (imul_px (-2001651/156250000) (2001651/156250000) pt105.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (868629793/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (603004231/2500000000) := sin_encl2 _ (381/128) (iadd (868629793/10000000000) (603004231/2500000000) (imul_nn (1637825967/10000000000) (6571283/40000000) pt105.2 hd10.1 (by norm_num)) (imul_nx (-384598087/5000000000) (384598087/5000000000) pt105.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-4996119843/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9706037749/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (868629793/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (603004231/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1579912551/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2657918831/10000000000) := imul_px (-1579912551/5000000000) (-2657918831/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (29733393/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (381373539/5000000000) := imul_nn (29733393/1250000000) (381373539/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (-285398211/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2628866279/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-44038319/62500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1090971613/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp52 rp53 h1 h2
  have hx11r : (34305488720276489521/960000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (5743492043970412499/160000000000000000) := imul_nn (34305488720276489521/960000000000000000) (5743492043970412499/160000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2264347/524288) (2349285/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (9011/2048) (42469/524288) (by norm_num) hx11
  have hc11r : (-1922530849/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2293368373/10000000000) := cos_encl2 _ (9011/2048) (isub (-1922530849/5000000000) (-2293368373/10000000000) (imul_py (-614851597/2000000000) (-1532086043/5000000000) pt106.1 hd11.1 (by norm_num)) (imul_nx (-770803713/10000000000) (770803713/10000000000) pt106.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-1952949053/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4617738541/5000000000) := sin_encl2 _ (9011/2048) (iadd (-1952949053/2000000000) (-4617738541/5000000000) (imul_py (-2378930141/2500000000) (-9484501783/10000000000) pt106.2 hd11.1 (by norm_num)) (imul_nx (-249024701/10000000000) (249024701/10000000000) pt106.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1922530849/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2293368373/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-1952949053/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4617738541/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-72458137/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-74404677/1250000000) := imul_px (-72458137/625000000) (-74404677/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (-588836533/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-2397042527/10000000000) := imul_px (-588836533/2000000000) (-2397042527/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-86062897/250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2033628863/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1998062741/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-4578985753/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp55 rp56 h1 h2
  have hx12r : (71100633970357233619/1920000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (53567132649499166401/1440000000000000000) := imul_nn (71100633970357233619/1920000000000000000) (53567132649499166401/1440000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1472109/262144) (1516179/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (11673/2048) (22035/262144) (by norm_num) hx12
  have hc12r : (1963234207/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1761721727/2000000000) := cos_encl2 _ (11673/2048) (isub (1963234207/2500000000) (1761721727/2000000000) (imul_nn (8316031309/10000000000) (4172757077/5000000000) pt107.1 hd12.1 (by norm_num)) (imul_nx (-463094481/10000000000) (463094481/10000000000) pt107.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1242159661/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4788339837/10000000000) := sin_encl2 _ (11673/2048) (iadd (-1242159661/2000000000) (-4788339837/10000000000) (imul_py (-2754650319/5000000000) (-85778711/156250000) pt107.2 hd12.1 (by norm_num)) (imul_px (-701497667/10000000000) (701497667/10000000000) pt107.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (1963234207/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (1761721727/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1242159661/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4788339837/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (1940851963/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (2542827813/10000000000) := imul_nn (1940851963/10000000000) (2542827813/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-448226029/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1183437353/10000000000) := imul_px (-448226029/2500000000) (-1183437353/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1501663917/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1144114169/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-11783217821/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-2881211553/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp109 rp110 h1 h2
  have hx13r : (24463631988340039729/640000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (5529261329881760351/144000000000000000) := imul_nn (24463631988340039729/640000000000000000) (5529261329881760351/144000000000000000) hT hL13 (by norm_num)
  have hx13 := ared 6 (550595/1048576) (732477/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1253/2048) (90941/1048576) (by norm_num) hx13
  have hc13r : (119642919/156250000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1085523563/1250000000) := cos_encl2 _ (1253/2048) (isub (119642919/156250000) (1085523563/1250000000) (imul_nn (8155274257/10000000000) (8186061063/10000000000) pt108.1 hd13.1 (by norm_num)) (imul_px (-498127441/10000000000) (498127441/10000000000) pt108.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (5011990967/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6453514771/10000000000) := sin_encl2 _ (1253/2048) (iadd (5011990967/10000000000) (6453514771/10000000000) (imul_nn (5721952457/10000000000) (5743553281/10000000000) pt108.2 hd13.1 (by norm_num)) (imul_px (-70996149/1000000000) (70996149/1000000000) pt108.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (119642919/156250000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (1085523563/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (5011990967/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (6453514771/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (1809145943/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (1204280913/5000000000) := imul_nn (1809145943/10000000000) (1204280913/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (59208889/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (447470979/2500000000) := imul_nn (59208889/500000000) (447470979/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (153741013/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (3492509251/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-10599040041/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-397253919/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp112 rp113 h1 h2
  have hx14r : (943891842153181727/24000000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (7111269856816923583/180000000000000000) := imul_nn (943891842153181727/24000000000000000) (7111269856816923583/180000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 6 (854353/524288) (947887/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (55/32) (46767/524288) (by norm_num) hx14
  have hc14r : (-58910227/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-586015617/10000000000) := cos_encl2 _ (55/32) (isub (-58910227/250000000) (-586015617/10000000000) (imul_py (-1474144723/10000000000) (-734139987/5000000000) pt111.1 hd14.1 (by norm_num)) (imul_px (-882264357/10000000000) (882264357/10000000000) pt111.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (4859951751/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10022243213/10000000000) := sin_encl2 _ (55/32) (iadd (4859951751/5000000000) (10022243213/10000000000) (imul_nn (9851398647/10000000000) (2472687017/2500000000) pt111.2 hd14.1 (by norm_num)) (imul_nx (-26299029/2000000000) (26299029/2000000000) pt111.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-58910227/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-586015617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (4859951751/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (10022243213/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-629777157/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-16600529/1250000000) := imul_px (-629777157/10000000000) (-16600529/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (440549461/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (669639653/2500000000) := imul_nn (440549461/2000000000) (669639653/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-322295131/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (685221427/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-65596037/78125000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-646990289/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-685221427/2000000000) (80573783/5000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-12569366841/1000000000) (-19283680353/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-4408440099/5000000000) (-116203703/625000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-137936655743/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (-4196358407/2000000000) := iadd (-137936655743/10000000000) (-4196358407/2000000000) (iadd (-25823955109/2000000000) (-19122532787/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-38598423/80000000) (102578599319/10000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (283058251/5000000000) (65596037/156250000) hM hI14 (by norm_num)
  have f3 := icmul (3083846227/1000000000) (4687477571/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (-46522769811/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (71174020547/10000000000) := isub (-46522769811/10000000000) (71174020547/10000000000) (isub (-9022949243/10000000000) (102012482817/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (58101851/10000000000) (314888579/10000000000) hM hr14 (by norm_num)
  have u2 := imul_nn (6565334233/2000000000) (10024598611/2500000000) hT hi14 (by norm_num)
  have hY := iadd (4110596627/1250000000) (40413283023/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-942785151/1000000000) (-1979128901/10000000000) hT hr14 (by norm_num)
  have v2 := imul_py (-669639653/5000000000) (-192740389/2000000000) hM hi14 (by norm_num)
  have hYI := isub (-1692829913/2000000000) (-127969919/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2243863083527/10000000000) (-2223063609483/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (4678168403/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (14761612767/5000000000) (28262674269/2000000000) hw hr14 (by norm_num)
  have g2 := imul_nn (0) (2506149653/5000000000) hwi hi14 (by norm_num)
  have hZ := iadd (14761612767/5000000000) (146325670651/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1178481439/10000000000) (0) hwi hr14 (by norm_num)
  have g4 := imul_py (-300515939327/5000000000) (-489684737463/10000000000) hw hi14 (by norm_num)
  have hZI := isub (61063282003/1250000000) (300515939327/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-15796756377/1000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (-4569149051/1250000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-43295069681/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (78983666037/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4569149051/1250000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_neg (d := (4569149051/1250000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 14 σ t (1/2) (9/16) (21557/1440) (2241951/8388608) (4569149051/1250000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (28613/1920) ≤ t) (h4 : t ≤ (21557/1440)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28613/1920) ≤ t ∧ t ≤ (21557/1440) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp68 rp69 h1 h2
  have hx2r : (3305503379555844597/320000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (7471086885674949269/720000000000000000) := imul_nn (3305503379555844597/320000000000000000) (7471086885674949269/720000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4242877/1048576) (4292163/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8335/2048) (24643/1048576) (by norm_num) hx2
  have hc2r : (-3090324857/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1160541719/2000000000) := cos_encl2 _ (8335/2048) (isub (-3090324857/5000000000) (-1160541719/2000000000) (imul_py (-2996253297/5000000000) (-1198170343/2000000000) pt97.1 hd2.1 (by norm_num)) (imul_nx (-2351789/125000000) (2351789/125000000) pt97.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-15911029/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-786257149/1000000000) := sin_encl2 _ (8335/2048) (iadd (-15911029/19531250) (-786257149/1000000000) (imul_py (-500350911/625000000) (-4001701881/5000000000) pt97.2 hd2.1 (by norm_num)) (imul_nx (-8802017/625000000) (8802017/625000000) pt97.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3090324857/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1160541719/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-15911029/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-786257149/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1046272587/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1881295047/5000000000) := imul_px (-1046272587/2500000000) (-1881295047/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-5516186429/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2549122803/5000000000) := imul_px (-5516186429/10000000000) (-2549122803/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1453727413/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3118704953/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5516186429/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2549122803/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp71 rp72 h1 h2
  have hx3r : (15717296707816982057/960000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (23682785106837611443/1440000000000000000) := imul_nn (15717296707816982057/960000000000000000) (23682785106837611443/1440000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1995197/524288) (2034243/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (3935/1024) (19523/524288) (by norm_num) hx3
  have hc3r : (-7881034269/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7395287779/10000000000) := cos_encl2 _ (3935/1024) (isub (-7881034269/10000000000) (-7395287779/10000000000) (imul_py (-1910202431/2500000000) (-1908878081/2500000000) pt98.1 hd3.1 (by norm_num)) (imul_nx (-48044909/2000000000) (48044909/2000000000) pt98.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-841965703/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-154055219/250000000) := sin_encl2 _ (3935/1024) (iadd (-841965703/1250000000) (-154055219/250000000) (imul_py (-6451203513/10000000000) (-6446730871/10000000000) pt98.2 hd3.1 (by norm_num)) (imul_nx (-284522111/10000000000) (284522111/10000000000) pt98.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7881034269/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7395287779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-841965703/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-154055219/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-26551109/62500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3721809511/10000000000) := imul_px (-26551109/62500000) (-3721809511/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-453851561/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-3101240663/10000000000) := imul_px (-453851561/1250000000) (-3101240663/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (391683053/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (503120079/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-9146998917/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-8199486269/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp74 rp75 h1 h2
  have hx4r : (6611006759116124209/320000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1494217377134032723/72000000000000000) := imul_nn (6611006759116124209/320000000000000000) (1494217377134032723/72000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (948659/524288) (997965/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1901/1024) (24653/524288) (by norm_num) hx4
  have hc4r : (-3268966909/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2363521907/10000000000) := cos_encl2 _ (1901/1024) (isub (-3268966909/10000000000) (-2363521907/10000000000) (imul_py (-704450497/2500000000) (-703671707/2500000000) pt99.1 hd4.1 (by norm_num)) (imul_px (-451164921/10000000000) (451164921/10000000000) pt99.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9451684217/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9727288143/10000000000) := sin_encl2 _ (1901/1024) (iadd (9451684217/10000000000) (9727288143/10000000000) (imul_nn (383367301/400000000) (1918957967/2000000000) pt99.2 hd4.1 (by norm_num)) (imul_nx (-33124577/2500000000) (33124577/2500000000) pt99.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-3268966909/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2363521907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9451684217/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9727288143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1498828433/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-993738211/10000000000) := imul_px (-1498828433/10000000000) (-993738211/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1986971169/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1114995689/2500000000) := imul_nn (1986971169/5000000000) (1114995689/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (67903779/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (190232773/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5173056579/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-3739503513/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp77 rp78 h1 h2
  have hx5r : (15350282329483402457/640000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (3469465307836107943/144000000000000000) := imul_nn (15350282329483402457/640000000000000000) (3469465307836107943/144000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (84131/16384) (85917/16384) hx5r (by norm_num)
  have hd5 := dtrig _ (2657/512) (893/16384) (by norm_num) hx5
  have hc5r : (820144511/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5075919057/10000000000) := cos_encl2 _ (2657/512) (isub (820144511/2000000000) (5075919057/10000000000) (imul_nn (286556913/625000000) (1147932751/2500000000) pt100.1 hd5.1 (by norm_num)) (imul_nx (-484188053/10000000000) (484188053/10000000000) pt100.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-913373767/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4310001721/5000000000) := sin_encl2 _ (2657/512) (iadd (-913373767/1000000000) (-4310001721/5000000000) (imul_py (-8883468151/10000000000) (-8870272961/10000000000) pt100.2 hd5.1 (by norm_num)) (imul_px (-250269519/10000000000) (250269519/10000000000) pt100.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (820144511/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (5075919057/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-913373767/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4310001721/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1499698547/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2052788453/10000000000) := imul_nn (1499698547/10000000000) (2052788453/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-3693839679/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-3152470441/10000000000) := imul_px (-3693839679/10000000000) (-3152470441/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (783801163/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3574650637/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-4433448129/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3445986977/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp80 rp81 h1 h2
  have hx6r : (51267613692995613173/1920000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (7724991775633673473/288000000000000000) := imul_nn (51267613692995613173/1920000000000000000) (7724991775633673473/288000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (102835/65536) (110797/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (1669/1024) (3981/65536) (by norm_num) hx6
  have hc6r : (-1196913441/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (678429/400000000) := cos_encl2 _ (1669/1024) (isub (-1196913441/10000000000) (678429/400000000) (imul_py (-73815139/1250000000) (-147357901/2500000000) pt101.1 hd6.1 (by norm_num)) (imul_px (-606392329/10000000000) (606392329/10000000000) pt101.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9928259943/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5009210181/5000000000) := sin_encl2 _ (1669/1024) (iadd (9928259943/10000000000) (5009210181/5000000000) (imul_nn (996413129/1000000000) (1996509803/2000000000) pt101.2 hd6.1 (by norm_num)) (imul_nx (-35871347/10000000000) (35871347/10000000000) pt101.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1196913441/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (678429/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9928259943/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5009210181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-109217659/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3095313/5000000000) := imul_px (-109217659/2500000000) (3095313/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3239876109/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (45708753/125000000) := imul_nn (3239876109/10000000000) (45708753/125000000) hp6 hs6 (by norm_num)
  have hS6 : (113073169/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3580841263/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5627020149/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1617636857/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp83 rp84 h1 h2
  have hx7r : (55678327094892946327/1920000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3495665423600382469/120000000000000000) := imul_nn (55678327094892946327/1920000000000000000) (3495665423600382469/120000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2027099/524288) (2096037/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (8053/2048) (34469/524288) (by norm_num) hx7
  have hc7r : (-468869277/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-655217427/1000000000) := cos_encl2 _ (8053/2048) (isub (-468869277/625000000) (-655217427/1000000000) (imul_py (-7034642857/10000000000) (-1403887969/2000000000) pt102.1 hd7.1 (by norm_num)) (imul_nx (-18690623/400000000) (18690623/400000000) pt102.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-7569794467/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1657364417/2500000000) := sin_encl2 _ (8053/2048) (iadd (-7569794467/10000000000) (-1657364417/2500000000) (imul_py (-1776826523/2500000000) (-7091946043/10000000000) pt102.2 hd7.1 (by norm_num)) (imul_nx (-3699907/80000000) (3699907/80000000) pt102.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-468869277/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-655217427/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-7569794467/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1657364417/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-313844371/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-485443783/2500000000) := imul_px (-313844371/1250000000) (-485443783/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (-2533475213/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1964678519/10000000000) := imul_px (-2533475213/10000000000) (-1964678519/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (-690011639/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1639066131/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-4080247681/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5199952233/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp86 rp87 h1 h2
  have hx8r : (59499060832058394313/1920000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (44826521314011431939/1440000000000000000) := imul_nn (59499060832058394313/1920000000000000000) (44826521314011431939/1440000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1535207/262144) (1572121/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (6069/1024) (18457/262144) (by norm_num) hx8
  have hc8r : (9102591887/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1202145827/1250000000) := cos_encl2 _ (6069/1024) (isub (9102591887/10000000000) (1202145827/1250000000) (imul_nn (1869653/2000000) (9371493503/10000000000) pt103.1 hd8.1 (by norm_num)) (imul_nx (-245673113/10000000000) (245673113/10000000000) pt103.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2074555917/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2820809427/10000000000) := sin_encl2 _ (6069/1024) (iadd (-2074555917/5000000000) (-2820809427/10000000000) (imul_py (-3489284961/10000000000) (-34806363/100000000) pt103.2 hd8.1 (by norm_num)) (imul_px (-659826873/10000000000) (659826873/10000000000) pt103.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (9102591887/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (1202145827/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2074555917/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2820809427/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (19387579/78125000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (597157997/2000000000) := imul_nn (19387579/78125000) (597157997/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-80509527/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-769028127/10000000000) := imul_px (-80509527/625000000) (-769028127/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (550793417/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1156214029/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4724323897/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-149224509/250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp89 rp90 h1 h2
  have hx9r : (15717296707823620273/480000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (47365570213656101827/1440000000000000000) := imul_nn (15717296707823620273/480000000000000000) (47365570213656101827/1440000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (174121/131072) (193623/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (2873/2048) (9751/131072) (by norm_num) hx9
  have hc9r : (466828689/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (150326829/625000000) := cos_encl2 _ (2873/2048) (isub (466828689/5000000000) (150326829/625000000) (imul_nn (416782559/2500000000) (835878203/5000000000) pt104.1 hd9.1 (by norm_num)) (imul_px (-366736429/5000000000) (366736429/5000000000) pt104.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (9707619199/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9983640323/10000000000) := sin_encl2 _ (2873/2048) (iadd (9707619199/10000000000) (9983640323/10000000000) (imul_nn (9601551/9765625) (4929635649/5000000000) pt104.2 hd9.1 (by norm_num)) (imul_px (-4974761/400000000) (4974761/400000000) pt104.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (466828689/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (150326829/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (9707619199/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (9983640323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (118237639/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (698868163/10000000000) := imul_nn (118237639/5000000000) (698868163/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2458730591/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2900866241/10000000000) := imul_nn (2458730591/10000000000) (2900866241/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (41814441/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5323724279/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-6989917203/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3068114119/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-2329129373/10000000000) (-125443323/2500000000) hM hS9 (by norm_num)
  have e2 := imul_px (-104640031351/10000000000) (-45722890253/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (1064138751/5000000000) (6289813467/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-52420441611/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (-19967425039/5000000000) := iadd (-52420441611/5000000000) (-19967425039/5000000000) (iadd (-26742290181/2500000000) (-9244932709/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3988122001/2000000000) (79696891863/10000000000) hT hS9 (by norm_num)
  have f2 := imul_nx (575271397/5000000000) (3058088777/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (22128575319/10000000000) (26107796169/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (-9225274941/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (45134219/8000000) := isub (-9225274941/10000000000) (45134219/8000000) (isub (4220630307/2500000000) (78546349069/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-152877411/5000000000) (-88678229/10000000000) hM hr9 (by norm_num)
  have u2 := imul_nn (29313191/8000000) (21713185263/5000000000) hT hi9 (by norm_num)
  have hY := iadd (4541966741/1250000000) (43337692297/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3524097463/10000000000) (5231076733/5000000000) hT hr9 (by norm_num)
  have v2 := imul_py (-1269128981/10000000000) (-922023971/10000000000) hM hi9 (by norm_num)
  have hYI := isub (2223060717/5000000000) (11731282447/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2243784958527/10000000000) (-2222985484483/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2328531901/1250000000) (37425347223/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-78405493607/5000000000) (-52568111043/10000000000) hw hr9 (by norm_num)
  have g2 := imul_nn (4580186093/10000000000) (1357074079/1250000000) hwi hi9 (by norm_num)
  have hZ := iadd (-152230801121/10000000000) (-41711518411/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (220256091/5000000000) (2615538367/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_py (-325446001913/5000000000) (-136643060351/2500000000) hw hi9 (by norm_num)
  have hZI := isub (273506376793/5000000000) (653507542193/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-63959636913/5000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (-11697786961/2000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-5012991631/5000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (12049141759/2000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11697786961/2000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_neg (d := (11697786961/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 9 σ t (9/16) (5/8) (21557/1440) (4874821/16777216) (11697786961/2000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (8545/576) ≤ t) (h4 : t ≤ (28613/1920)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (8545/576) ≤ t ∧ t ≤ (28613/1920) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp114 rp115 h1 h2
  have hx2r : (65810473976408607/6400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9916510138693571621/960000000000000000) := imul_nn (65810473976408607/6400000000000000) (9916510138693571621/960000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2096829/524288) (2121539/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (8239/2048) (12355/524288) (by norm_num) hx2
  have hc2r : (-1308576079/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6177453401/10000000000) := cos_encl2 _ (8239/2048) (isub (-1308576079/2000000000) (-6177453401/10000000000) (imul_py (-795131251/1250000000) (-1589820947/2500000000) pt67.1 hd2.1 (by norm_num)) (imul_nx (-181830387/10000000000) (181830387/10000000000) pt67.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7865925069/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-945497827/1250000000) := sin_encl2 _ (8239/2048) (iadd (-7865925069/10000000000) (-945497827/1250000000) (imul_py (-1543205013/2000000000) (-385694131/500000000) pt67.2 hd2.1 (by norm_num)) (imul_nx (-37475001/2500000000) (37475001/2500000000) pt67.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1308576079/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6177453401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7865925069/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-945497827/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4242533961/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3835758507/10000000000) := imul_px (-4242533961/10000000000) (-3835758507/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-2550211239/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4696694379/10000000000) := imul_px (-2550211239/5000000000) (-4696694379/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (5757466039/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6164241493/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-2550211239/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4696694379/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp116 rp117 h1 h2
  have hx3r : (938764200666103601/57600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31434593415686068387/1920000000000000000) := imul_nn (938764200666103601/57600000000000000) (31434593415686068387/1920000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (122267/32768) (124709/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (3859/1024) (1221/32768) (by norm_num) hx3
  have hc3r : (-1663349397/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7873902643/10000000000) := cos_encl2 _ (3859/1024) (isub (-1663349397/2000000000) (-7873902643/10000000000) (imul_py (-8098135787/10000000000) (-8092513841/10000000000) pt70.1 hd3.1 (by norm_num)) (imul_nx (-109305599/5000000000) (109305599/5000000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1233725053/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-111220949/200000000) := sin_encl2 _ (3859/1024) (iadd (-1233725053/2000000000) (-111220949/200000000) (imul_py (-5866872829/10000000000) (-2931399943/5000000000) pt70.2 hd3.1 (by norm_num)) (imul_nx (-75438109/2500000000) (75438109/2500000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1663349397/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7873902643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1233725053/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-111220949/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4185552651/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-462465209/1250000000) := imul_px (-4185552651/10000000000) (-462465209/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (-1552235861/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-65324429/250000000) := imul_px (-1552235861/5000000000) (-65324429/250000000) hp3 hs3 (by norm_num)
  have hS3 : (392978347/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2464519821/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-41024471/50000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-7309671539/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp118 rp119 h1 h2
  have hx4r : (394862843858716537/19200000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1983302027737443907/96000000000000000) := imul_nn (394862843858716537/19200000000000000) (1983302027737443907/96000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1799581/1048576) (1898083/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3611/2048) (49251/1048576) (by norm_num) hx4
  have hc4r : (-2373055163/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-181111121/1250000000) := cos_encl2 _ (3611/2048) (isub (-2373055163/10000000000) (-181111121/1250000000) (imul_py (-1912026609/10000000000) (-954958761/5000000000) pt73.1 hd4.1 (by norm_num)) (imul_px (-230514277/5000000000) (230514277/5000000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9714871917/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9905312577/10000000000) := sin_encl2 _ (3611/2048) (iadd (9714871917/10000000000) (9905312577/10000000000) (imul_nn (4902339343/5000000000) (613469113/625000000) pt73.2 hd4.1 (by norm_num)) (imul_nx (-89806769/10000000000) (89806769/10000000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2373055163/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-181111121/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9714871917/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9905312577/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-997747159/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-558622887/10000000000) := imul_px (-997747159/10000000000) (-558622887/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (3745593981/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4164672457/10000000000) := imul_nn (3745593981/10000000000) (4164672457/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (574166229/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (952948467/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-4459300219/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1572499541/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp120 rp121 h1 h2
  have hx5r : (916843130782760801/38400000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4605084698850236887/192000000000000000) := imul_nn (916843130782760801/38400000000000000) (4605084698850236887/192000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (5270735/1048576) (5385009/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5203/1024) (57137/1048576) (by norm_num) hx5
  have hc5r : (1545036321/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (822399919/2000000000) := cos_encl2 _ (5203/1024) (isub (1545036321/5000000000) (822399919/2000000000) (imul_nn (359836111/1000000000) (3603711127/10000000000) pt76.1 hd5.1 (by norm_num)) (imul_nx (-127072117/2500000000) (127072117/2500000000) pt76.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9524456707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9117875279/10000000000) := sin_encl2 _ (5203/1024) (iadd (-9524456707/10000000000) (-9117875279/10000000000) (imul_py (-1865618033/2000000000) (-9314241821/10000000000) pt76.2 hd5.1 (by norm_num)) (imul_px (-98183271/5000000000) (98183271/5000000000) pt76.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1545036321/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (822399919/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9524456707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9117875279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1021942953/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (375955991/2500000000) := imul_nn (1021942953/10000000000) (375955991/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-435405753/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-753861597/2500000000) := imul_px (-435405753/1250000000) (-753861597/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (798054591/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1704860449/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7942546243/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-616044547/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp122 rp123 h1 h2
  have hx6r : (3062116932909149789/115200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10253522738609560657/384000000000000000) := imul_nn (3062116932909149789/115200000000000000) (10253522738609560657/384000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (379619/262144) (411421/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (1545/1024) (15901/262144) (by norm_num) hx6
  have hc6r : (6563047/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1225084643/10000000000) := cos_encl2 _ (1545/1024) (isub (6563047/5000000000) (1225084643/10000000000) (imul_nn (61853537/1000000000) (619675367/10000000000) pt79.1 hd6.1 (by norm_num)) (imul_px (-151352319/2500000000) (151352319/2500000000) pt79.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9924832387/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2003673923/2000000000) := sin_encl2 _ (1545/1024) (iadd (9924832387/10000000000) (2003673923/2000000000) (imul_nn (9962420347/10000000000) (1996156331/2000000000) pt79.2 hd6.1 (by norm_num)) (imul_px (-939699/250000000) (939699/250000000) pt79.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (6563047/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1225084643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9924832387/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2003673923/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (30637/80000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (199890319/5000000000) := imul_nn (30637/80000000) (199890319/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (2895636241/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3269284467/10000000000) := imul_nn (2895636241/10000000000) (3269284467/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1599938807/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (119046923/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2523455001/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2891161003/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp124 rp125 h1 h2
  have hx7r : (3325560444733933711/115200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (4639860591245430421/160000000000000000) := imul_nn (3325560444733933711/115200000000000000) (4639860591245430421/160000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1958199/524288) (2027209/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (973/256) (34505/524288) (by norm_num) hx7
  have hc7r : (-8307983561/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3742343051/5000000000) := cos_encl2 _ (973/256) (isub (-8307983561/10000000000) (-3742343051/5000000000) (imul_py (-7904894567/10000000000) (-985971887/1250000000) pt82.1 hd7.1 (by norm_num)) (imul_nx (-201544497/5000000000) (201544497/5000000000) pt82.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-3322500907/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2795623439/5000000000) := sin_encl2 _ (973/256) (iadd (-3322500907/5000000000) (-2795623439/5000000000) (imul_py (-6124756477/10000000000) (-1222298443/2000000000) pt82.2 hd7.1 (by norm_num)) (imul_nx (-520245337/10000000000) (520245337/10000000000) pt82.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-8307983561/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3742343051/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-3322500907/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2795623439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-2462121953/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-491030487/2500000000) := imul_px (-2462121953/10000000000) (-491030487/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (-1969287099/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1467247999/10000000000) := imul_px (-1969287099/10000000000) (-1467247999/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (-431091573/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (461344897/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7016197101/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-2179204501/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp126 rp127 h1 h2
  have hx8r : (3553765594729241809/115200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59499060832110641651/1920000000000000000) := imul_nn (3553765594729241809/115200000000000000) (59499060832110641651/1920000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5993563/1048576) (6140837/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5925/1024) (73637/1048576) (by norm_num) hx8
  have hc8r : (4216691061/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9124780613/10000000000) := cos_encl2 _ (5925/1024) (isub (4216691061/5000000000) (9124780613/10000000000) (imul_nn (2192061041/2500000000) (8789918571/10000000000) pt85.1 hd8.1 (by norm_num)) (imul_nx (-167431021/5000000000) (167431021/5000000000) pt85.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5385646129/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2069665759/5000000000) := sin_encl2 _ (5925/1024) (iadd (-5385646129/10000000000) (-2069665759/5000000000) (imul_py (-2384183903/5000000000) (-4756609841/10000000000) pt85.2 hd8.1 (by norm_num)) (imul_px (-617278323/10000000000) (617278323/10000000000) pt85.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (4216691061/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (9124780613/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5385646129/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2069665759/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (403791491/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (310957759/1250000000) := imul_nn (403791491/2000000000) (310957759/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-1468272847/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2477397/25000000) := imul_px (-1468272847/10000000000) (-2477397/25000000) hp8 hs8 (by norm_num)
  have hS8 : (1156774309/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (216652083/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2121117487/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2674683901/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp128 rp129 h1 h2
  have hx9r : (938764200666500089/28800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62869186831346757043/1920000000000000000) := imul_nn (938764200666500089/28800000000000000) (62869186831346757043/1920000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (1237371/1048576) (1393285/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2569/2048) (77957/1048576) (by norm_num) hx9
  have hc9r : (2396339279/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (152721659/400000000) := cos_encl2 _ (2569/2048) (isub (2396339279/10000000000) (152721659/400000000) (imul_nn (775722717/2500000000) (1555744943/5000000000) pt88.1 hd9.1 (by norm_num)) (imul_px (-706551589/10000000000) (706551589/10000000000) pt88.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (924602141/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2433734251/2500000000) := sin_encl2 _ (2569/2048) (iadd (924602141/1000000000) (2433734251/2500000000) (imul_nn (4738673479/5000000000) (148493929/156250000) pt88.2 hd9.1 (by norm_num)) (imul_px (-57831387/2500000000) (57831387/2500000000) pt88.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2396339279/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (152721659/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (924602141/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2433734251/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (529061679/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (193405741/2000000000) := imul_nn (529061679/10000000000) (193405741/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (1020664239/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (308206563/1250000000) := imul_nn (1020664239/5000000000) (308206563/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (421458997/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1060014073/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-644314147/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1441857649/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-1987526387/10000000000) (-263411873/5000000000) hM hS9 (by norm_num)
  have e2 := imul_px (-48009793459/5000000000) (-42780116703/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (4761555111/10000000000) (1740651669/2000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-46622779097/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (-4325460263/1250000000) := iadd (-46622779097/5000000000) (-4325460263/1250000000) (iadd (-19601422661/2000000000) (-43306940449/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (25009493953/10000000000) (39492425353/5000000000) hT hS9 (by norm_num)
  have f2 := imul_nx (90116103/1000000000) (604044513/2500000000) hM hI9 (by norm_num)
  have f3 := icmul (9185978151/5000000000) (2773859067/1250000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (80488673/2000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (29855866687/5000000000) := isub (80488673/2000000000) (29855866687/5000000000) (isub (22593315901/10000000000) (19520922419/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-72527153/2000000000) (-82665887/5000000000) hM hr9 (by norm_num)
  have u2 := imul_nn (3028324973/1000000000) (459308041/125000000) hT hi9 (by norm_num)
  have hY := iadd (5984122793/2000000000) (18289655753/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1962166687/2500000000) (14411246009/10000000000) hT hr9 (by norm_num)
  have v2 := imul_py (-924619689/10000000000) (-637915149/10000000000) hM hi9 (by norm_num)
  have hYI := isub (8486581897/10000000000) (7667932849/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-555863558621/2500000000) (-1101372989607/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (37087673611/10000000000) (28613/5120) hT h2s (by norm_num)
  have g1 := imul_py (-2150144069/100000000) (-116538848617/10000000000) hw hr9 (by norm_num)
  have g2 := imul_nn (473175777/625000000) (1377924123/1000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-51860898617/2500000000) (-102759607387/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1962166687/10000000000) (2702108627/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_py (-548226550079/10000000000) (-112413202429/2500000000) hw hi9 (by norm_num)
  have hZI := isub (451614976403/10000000000) (553630767333/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-11345598797/1000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (-12628866733/2500000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-3083869333/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (12118930647/2000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12628866733/2500000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_neg (d := (12628866733/2500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 9 σ t (5/8) (11/16) (28613/1920) (132791/524288) (12628866733/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (8545/576) ≤ t) (h4 : t ≤ (28613/1920)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (8545/576) ≤ t ∧ t ≤ (28613/1920) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (65810473976408607/6400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9916510138693571621/960000000000000000) := imul_nn (65810473976408607/6400000000000000) (9916510138693571621/960000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2096829/524288) (2121539/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (8239/2048) (12355/524288) (by norm_num) hx2
  have hc2r : (-1308576079/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6177453401/10000000000) := cos_encl2 _ (8239/2048) (isub (-1308576079/2000000000) (-6177453401/10000000000) (imul_py (-795131251/1250000000) (-1589820947/2500000000) pt67.1 hd2.1 (by norm_num)) (imul_nx (-181830387/10000000000) (181830387/10000000000) pt67.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7865925069/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-945497827/1250000000) := sin_encl2 _ (8239/2048) (iadd (-7865925069/10000000000) (-945497827/1250000000) (imul_py (-1543205013/2000000000) (-385694131/500000000) pt67.2 hd2.1 (by norm_num)) (imul_nx (-37475001/2500000000) (37475001/2500000000) pt67.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1308576079/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6177453401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7865925069/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-945497827/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4062664589/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1836567457/5000000000) := imul_px (-4062664589/10000000000) (-1836567457/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-2442090739/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4497569927/10000000000) := imul_px (-2442090739/5000000000) (-4497569927/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (5937335411/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3163432543/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-2442090739/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4497569927/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (938764200666103601/57600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31434593415686068387/1920000000000000000) := imul_nn (938764200666103601/57600000000000000) (31434593415686068387/1920000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (122267/32768) (124709/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (3859/1024) (1221/32768) (by norm_num) hx3
  have hc3r : (-1663349397/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7873902643/10000000000) := cos_encl2 _ (3859/1024) (isub (-1663349397/2000000000) (-7873902643/10000000000) (imul_py (-8098135787/10000000000) (-8092513841/10000000000) pt70.1 hd3.1 (by norm_num)) (imul_nx (-109305599/5000000000) (109305599/5000000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1233725053/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-111220949/200000000) := sin_encl2 _ (3859/1024) (iadd (-1233725053/2000000000) (-111220949/200000000) (imul_py (-5866872829/10000000000) (-2931399943/5000000000) pt70.2 hd3.1 (by norm_num)) (imul_nx (-75438109/2500000000) (75438109/2500000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1663349397/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7873902643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1233725053/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-111220949/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3907804043/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3454211789/10000000000) := imul_px (-3907804043/10000000000) (-3454211789/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2898462439/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-609895643/2500000000) := imul_px (-2898462439/10000000000) (-609895643/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (253691421/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2872653297/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-7782643917/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-6937152499/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (394862843858716537/19200000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1983302027737443907/96000000000000000) := imul_nn (394862843858716537/19200000000000000) (1983302027737443907/96000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1799581/1048576) (1898083/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3611/2048) (49251/1048576) (by norm_num) hx4
  have hc4r : (-2373055163/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-181111121/1250000000) := cos_encl2 _ (3611/2048) (isub (-2373055163/10000000000) (-181111121/1250000000) (imul_py (-1912026609/10000000000) (-954958761/5000000000) pt73.1 hd4.1 (by norm_num)) (imul_px (-230514277/5000000000) (230514277/5000000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9714871917/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9905312577/10000000000) := sin_encl2 _ (3611/2048) (iadd (9714871917/10000000000) (9905312577/10000000000) (imul_nn (4902339343/5000000000) (613469113/625000000) pt73.2 hd4.1 (by norm_num)) (imul_nx (-89806769/10000000000) (89806769/10000000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2373055163/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-181111121/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9714871917/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9905312577/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-45746913/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-256129691/5000000000) := imul_px (-45746913/500000000) (-256129691/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (3434724399/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3819021823/10000000000) := imul_nn (3434724399/10000000000) (3819021823/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (278648277/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (472078783/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2173959759/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-779532669/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (916843130782760801/38400000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4605084698850236887/192000000000000000) := imul_nn (916843130782760801/38400000000000000) (4605084698850236887/192000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (5270735/1048576) (5385009/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5203/1024) (57137/1048576) (by norm_num) hx5
  have hc5r : (1545036321/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (822399919/2000000000) := cos_encl2 _ (5203/1024) (isub (1545036321/5000000000) (822399919/2000000000) (imul_nn (359836111/1000000000) (3603711127/10000000000) pt76.1 hd5.1 (by norm_num)) (imul_nx (-127072117/2500000000) (127072117/2500000000) pt76.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9524456707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9117875279/10000000000) := sin_encl2 _ (5203/1024) (iadd (-9524456707/10000000000) (-9117875279/10000000000) (imul_py (-1865618033/2000000000) (-9314241821/10000000000) pt76.2 hd5.1 (by norm_num)) (imul_px (-98183271/5000000000) (98183271/5000000000) pt76.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1545036321/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (822399919/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9524456707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9117875279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (924146737/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (4249731/31250000) := imul_nn (924146737/10000000000) (4249731/31250000) hp5 hc5 (by norm_num)
  have hi5 : (-629982613/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2726879161/10000000000) := imul_px (-629982613/2000000000) (-2726879161/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (407747969/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (744061567/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7497832583/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5845009837/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (3062116932909149789/115200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10253522738609560657/384000000000000000) := imul_nn (3062116932909149789/115200000000000000) (10253522738609560657/384000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (379619/262144) (411421/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (1545/1024) (15901/262144) (by norm_num) hx6
  have hc6r : (6563047/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1225084643/10000000000) := cos_encl2 _ (1545/1024) (isub (6563047/5000000000) (1225084643/10000000000) (imul_nn (61853537/1000000000) (619675367/10000000000) pt79.1 hd6.1 (by norm_num)) (imul_px (-151352319/2500000000) (151352319/2500000000) pt79.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9924832387/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2003673923/2000000000) := sin_encl2 _ (1545/1024) (iadd (9924832387/10000000000) (2003673923/2000000000) (imul_nn (9962420347/10000000000) (1996156331/2000000000) pt79.2 hd6.1 (by norm_num)) (imul_px (-939699/250000000) (939699/250000000) pt79.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (6563047/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1225084643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9924832387/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2003673923/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (684781/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (71485401/2000000000) := imul_nn (684781/2000000000) (71485401/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (1294432719/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (146146467/500000000) := imul_nn (1294432719/5000000000) (146146467/500000000) hp6 hs6 (by norm_num)
  have hS6 : (1633731/8000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (101943371/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-981793429/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2922080497/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (3325560444733933711/115200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (4639860591245430421/160000000000000000) := imul_nn (3325560444733933711/115200000000000000) (4639860591245430421/160000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1958199/524288) (2027209/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (973/256) (34505/524288) (by norm_num) hx7
  have hc7r : (-8307983561/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3742343051/5000000000) := cos_encl2 _ (973/256) (isub (-8307983561/10000000000) (-3742343051/5000000000) (imul_py (-7904894567/10000000000) (-985971887/1250000000) pt82.1 hd7.1 (by norm_num)) (imul_nx (-201544497/5000000000) (201544497/5000000000) pt82.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-3322500907/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2795623439/5000000000) := sin_encl2 _ (973/256) (iadd (-3322500907/5000000000) (-2795623439/5000000000) (imul_py (-6124756477/10000000000) (-1222298443/2000000000) pt82.2 hd7.1 (by norm_num)) (imul_nx (-520245337/10000000000) (520245337/10000000000) pt82.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-8307983561/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3742343051/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-3322500907/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2795623439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-272521639/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1739201037/10000000000) := imul_px (-272521639/1250000000) (-1739201037/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-174377503/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-649613239/5000000000) := imul_px (-174377503/1000000000) (-649613239/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (-69004681/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2338533803/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-266109687/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-168852279/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (3553765594729241809/115200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59499060832110641651/1920000000000000000) := imul_nn (3553765594729241809/115200000000000000) (59499060832110641651/1920000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5993563/1048576) (6140837/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5925/1024) (73637/1048576) (by norm_num) hx8
  have hc8r : (4216691061/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9124780613/10000000000) := cos_encl2 _ (5925/1024) (isub (4216691061/5000000000) (9124780613/10000000000) (imul_nn (2192061041/2500000000) (8789918571/10000000000) pt85.1 hd8.1 (by norm_num)) (imul_nx (-167431021/5000000000) (167431021/5000000000) pt85.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5385646129/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2069665759/5000000000) := sin_encl2 _ (5925/1024) (iadd (-5385646129/10000000000) (-2069665759/5000000000) (imul_py (-2384183903/5000000000) (-4756609841/10000000000) pt85.2 hd8.1 (by norm_num)) (imul_px (-617278323/10000000000) (617278323/10000000000) pt85.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (4216691061/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (9124780613/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5385646129/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2069665759/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1772899093/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (273060181/1250000000) := imul_nn (1772899093/10000000000) (273060181/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-1289328977/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-217546679/2500000000) := imul_px (-1289328977/10000000000) (-217546679/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (1634889731/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4523015251/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-496379447/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-5091493691/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-706721133/5000000000) (-399143/9765625) hM hS8 (by norm_num)
  have e2 := imul_px (-59178771321/5000000000) (-75532662481/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (1772899093/1250000000) (273060181/156250000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (-26396948041/2500000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (-58465533329/10000000000) := iadd (-26396948041/2500000000) (-58465533329/10000000000) (iadd (-29942746227/2500000000) (-75941384913/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (24253702693/10000000000) (33702352963/5000000000) hT hS8 (by norm_num)
  have f2 := imul_nx (636436711/5000000000) (496379447/2000000000) hM hI8 (by norm_num)
  have f3 := icmul (-1289328977/1250000000) (-217546679/312500000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (14366649593/5000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (238895201/31250000) := isub (14366649593/5000000000) (238895201/31250000) (isub (10885902729/5000000000) (8266479063/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-682650453/10000000000) (-443224773/10000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-3842871877/2000000000) (-12909280361/10000000000) hT hi8 (by norm_num)
  have hY := iadd (-9948504919/5000000000) (-6676252567/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (13150540581/5000000000) (32554462329/10000000000) hT hr8 (by norm_num)
  have v2 := imul_nx (217546679/10000000000) (201457653/5000000000) hM hi8 (by norm_num)
  have hYI := isub (809317683/312500000) (646738313/200000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-555804964871/2500000000) (-1101255802107/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3476969401/625000000) (37256510417/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-485658253787/10000000000) (-390483082543/10000000000) hw hr8 (by norm_num)
  have g2 := imul_px (-9607179693/10000000000) (-968196027/2000000000) hwi hi8 (by norm_num)
  have hZ := iadd (-12381635837/250000000) (-197662031339/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1972581087/2000000000) (3255446233/2000000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (95829816991/5000000000) (71661544677/2500000000) hw hi8 (by norm_num)
  have hZI := isub (-276783273273/10000000000) (-175382402817/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-10407055453/1000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (-13158746849/2500000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1210210283/1250000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (61670481363/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13158746849/2500000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_neg (d := (13158746849/2500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (1210210283/1250000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (11/16) (3/4) (28613/1920) (2008241/8388608) (13158746849/2500000000) (1210210283/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

end RB2_H1_c2
end EM

#print axioms EM.RB2_H1_c2.tile0
#print axioms EM.RB2_H1_c2.tile1
#print axioms EM.RB2_H1_c2.tile2
#print axioms EM.RB2_H1_c2.tile3
#print axioms EM.RB2_H1_c2.tile4
#print axioms EM.RB2_H1_c2.tile5
#print axioms EM.RB2_H1_c2.tile6
#print axioms EM.RB2_H1_c2.tile7
