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
namespace RB2_H1_c3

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

theorem pt0 : ((-2996253297/5000000000) ≤ Real.cos (8335/2048) ∧ Real.cos (8335/2048) ≤ (-5992506593/10000000000)) ∧ ((-500350911/625000000) ≤ Real.sin (8335/2048) ∧ Real.sin (8335/2048) ≤ (-320224583/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 11 16 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 10 16 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1910202431/2500000000) ≤ Real.cos (3935/1024) ∧ Real.cos (3935/1024) ≤ (-7640809723/10000000000)) ∧ ((-6451203513/10000000000) ≤ Real.sin (3935/1024) ∧ Real.sin (3935/1024) ≤ (-806400439/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 11 16 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 10 16 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-704450497/2500000000) ≤ Real.cos (1901/1024) ∧ Real.cos (1901/1024) ≤ (-2817801987/10000000000)) ∧ ((4797394917/5000000000) ≤ Real.sin (1901/1024) ∧ Real.sin (1901/1024) ≤ (1918957967/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 11 16 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 10 16 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((4591731003/10000000000) ≤ Real.cos (2657/512) ∧ Real.cos (2657/512) ≤ (1147932751/2500000000)) ∧ ((-8883468151/10000000000) ≤ Real.sin (2657/512) ∧ Real.sin (2657/512) ≤ (-177669363/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 11 16 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 10 16 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-73815139/1250000000) ≤ Real.cos (1669/1024) ∧ Real.cos (1669/1024) ≤ (-590521111/10000000000)) ∧ ((4991274507/5000000000) ≤ Real.sin (1669/1024) ∧ Real.sin (1669/1024) ≤ (1996509803/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 11 16 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 10 16 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-7034642857/10000000000) ≤ Real.cos (8053/2048) ∧ Real.cos (8053/2048) ≤ (-879330357/1250000000)) ∧ ((-1776826523/2500000000) ≤ Real.sin (8053/2048) ∧ Real.sin (8053/2048) ≤ (-7107306091/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 11 16 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 10 16 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((4685746751/5000000000) ≤ Real.cos (6069/1024) ∧ Real.cos (6069/1024) ≤ (9371493503/10000000000)) ∧ ((-3489284961/10000000000) ≤ Real.sin (6069/1024) ∧ Real.sin (6069/1024) ≤ (-21808031/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 11 16 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 10 16 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 12 16 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 11 16 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 12 16 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 11 16 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 12 16 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 11 16 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 12 16 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 11 16 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 12 16 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 11 16 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 12 16 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 11 16 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-110187089/156250000) ≤ Real.cos (503/128) ∧ Real.cos (503/128) ≤ (-1410394739/2000000000)) ∧ ((-7090110507/10000000000) ≤ Real.sin (503/128) ∧ Real.sin (503/128) ≤ (-3545055253/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (13/16) 13 16 (9552849/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 12 16 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-4438376483/5000000000) ≤ Real.cos (3707/1024) ∧ Real.cos (3707/1024) ≤ (-1775350593/2000000000)) ∧ ((-184187977/400000000) ≤ Real.sin (3707/1024) ∧ Real.sin (3707/1024) ≤ (-143896857/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (13/16) 13 16 (6871613/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 12 16 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-1954899/400000000) ≤ Real.cos (3227/2048) ∧ Real.cos (3227/2048) ≤ (-24436237/5000000000)) ∧ ((9999880573/10000000000) ≤ Real.sin (3227/2048) ∧ Real.sin (3227/2048) ≤ (4999940287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (13/16) 13 16 (5439337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 12 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1508030383/10000000000) ≤ Real.cos (9961/2048) ∧ Real.cos (9961/2048) ≤ (94251899/625000000)) ∧ ((-617852393/625000000) ≤ Real.sin (9961/2048) ∧ Real.sin (9961/2048) ≤ (-9885638287/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (13/16) 13 16 (2268697/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 12 16 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((2995250063/10000000000) ≤ Real.cos (1297/1024) ∧ Real.cos (1297/1024) ≤ (187203129/625000000)) ∧ ((19081769/20000000) ≤ Real.sin (1297/1024) ∧ Real.sin (1297/1024) ≤ (9540884501/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (13/16) 13 16 (3912657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 12 16 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9224209077/10000000000) ≤ Real.cos (3623/1024) ∧ Real.cos (3623/1024) ≤ (-2306052269/2500000000)) ∧ ((-482732569/1250000000) ≤ Real.sin (3623/1024) ∧ Real.sin (3623/1024) ≤ (-3861860551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (13/16) 13 16 (3452053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 12 16 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((1781122643/2500000000) ≤ Real.cos (11275/2048) ∧ Real.cos (11275/2048) ≤ (7124490573/10000000000)) ∧ ((-438577397/625000000) ≤ Real.sin (11275/2048) ∧ Real.sin (11275/2048) ≤ (-7017238351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (13/16) 13 16 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 12 16 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 14 16 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((2:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4776427/8388608) :=
  rpow_hi 2 (by norm_num) (13/16) 13 16 (4776427/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 14 16 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((3:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3435809/8388608) :=
  rpow_hi 3 (by norm_num) (13/16) 13 16 (3435809/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 14 16 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((4:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (2719671/8388608) :=
  rpow_hi 4 (by norm_num) (13/16) 13 16 (2719671/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 14 16 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((5:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4537399/16777216) :=
  rpow_hi 5 (by norm_num) (13/16) 13 16 (4537399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 14 16 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((6:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1956331/8388608) :=
  rpow_hi 6 (by norm_num) (13/16) 13 16 (1956331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 14 16 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((7:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (1726029/8388608) :=
  rpow_hi 7 (by norm_num) (13/16) 13 16 (1726029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-839452383/1250000000) ≤ Real.cos (8143/2048) ∧ Real.cos (8143/2048) ≤ (-6715619063/10000000000)) ∧ ((-7409484503/10000000000) ≤ Real.sin (8143/2048) ∧ Real.sin (8143/2048) ≤ (-3704742251/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-4255437183/5000000000) ≤ Real.cos (3783/1024) ∧ Real.cos (3783/1024) ≤ (-1702174873/2000000000)) ∧ ((-5250239761/10000000000) ≤ Real.sin (3783/1024) ∧ Real.sin (3783/1024) ≤ (-65627997/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((-492386997/5000000000) ≤ Real.cos (3419/2048) ∧ Real.cos (3419/2048) ≤ (-984773993/10000000000)) ∧ ((2487848219/2500000000) ≤ Real.sin (3419/2048) ∧ Real.sin (3419/2048) ≤ (9951392877/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((2568669621/10000000000) ≤ Real.cos (10183/2048) ∧ Real.cos (10183/2048) ≤ (1284334811/5000000000)) ∧ ((-2416116931/2500000000) ≤ Real.sin (10183/2048) ∧ Real.sin (10183/2048) ≤ (-9664467723/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((182079621/1000000000) ≤ Real.cos (1421/1024) ∧ Real.cos (1421/1024) ≤ (1820796211/10000000000)) ∧ ((9832837899/10000000000) ≤ Real.sin (1421/1024) ∧ Real.sin (1421/1024) ≤ (98328379/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-4319482677/5000000000) ≤ Real.cos (7515/2048) ∧ Real.cos (7515/2048) ≤ (-8638965353/10000000000)) ∧ ((-5036693123/10000000000) ≤ Real.sin (7515/2048) ∧ Real.sin (7515/2048) ≤ (-2518346561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 8 8 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 7 8 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 8 8 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((3:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (6415625/16777216) :=
  rpow_hi 3 (by norm_num) (7/8) 7 8 (6415625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 8 8 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((4:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (4987899/16777216) :=
  rpow_hi 4 (by norm_num) (7/8) 7 8 (4987899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 8 8 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((5:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1025797/4194304) :=
  rpow_hi 5 (by norm_num) (7/8) 7 8 (1025797/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 8 8 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((6:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3498145/16777216) :=
  rpow_hi 6 (by norm_num) (7/8) 7 8 (3498145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 7 (by norm_num) (1) 8 8 (2396743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((7:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3056747/16777216) :=
  rpow_hi 7 (by norm_num) (7/8) 7 8 (3056747/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (28613/1920) ≤ t) (h4 : t ≤ (21557/1440)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28613/1920) ≤ t ∧ t ≤ (21557/1440) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (3305503379555844597/320000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (7471086885674949269/720000000000000000) := imul_nn (3305503379555844597/320000000000000000) (7471086885674949269/720000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4242877/1048576) (4292163/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8335/2048) (24643/1048576) (by norm_num) hx2
  have hc2r : (-3090324857/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1160541719/2000000000) := cos_encl2 _ (8335/2048) (isub (-3090324857/5000000000) (-1160541719/2000000000) (imul_py (-2996253297/5000000000) (-1198170343/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2351789/125000000) (2351789/125000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-15911029/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-786257149/1000000000) := sin_encl2 _ (8335/2048) (iadd (-15911029/19531250) (-786257149/1000000000) (imul_py (-500350911/625000000) (-4001701881/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-8802017/625000000) (8802017/625000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3090324857/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1160541719/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-15911029/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-786257149/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4007656373/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3603068677/10000000000) := imul_px (-4007656373/10000000000) (-3603068677/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-5282318387/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4882096799/10000000000) := imul_px (-5282318387/10000000000) (-4882096799/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (5992343627/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6396931323/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5282318387/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4882096799/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15717296707816982057/960000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (23682785106837611443/1440000000000000000) := imul_nn (15717296707816982057/960000000000000000) (23682785106837611443/1440000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1995197/524288) (2034243/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (3935/1024) (19523/524288) (by norm_num) hx3
  have hc3r : (-7881034269/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7395287779/10000000000) := cos_encl2 _ (3935/1024) (isub (-7881034269/10000000000) (-7395287779/10000000000) (imul_py (-1910202431/2500000000) (-1908878081/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-48044909/2000000000) (48044909/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-841965703/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-154055219/250000000) := sin_encl2 _ (3935/1024) (iadd (-841965703/1250000000) (-154055219/250000000) (imul_py (-6451203513/10000000000) (-6446730871/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-284522111/10000000000) (284522111/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7881034269/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7395287779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-841965703/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-154055219/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1983136191/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-694966847/2000000000) := imul_px (-1983136191/5000000000) (-694966847/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (-3389875187/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-723861417/2500000000) := imul_px (-3389875187/10000000000) (-723861417/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (405214249/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (45657767/156250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-4336096787/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-7777542467/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (6611006759116124209/320000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1494217377134032723/72000000000000000) := imul_nn (6611006759116124209/320000000000000000) (1494217377134032723/72000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (948659/524288) (997965/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1901/1024) (24653/524288) (by norm_num) hx4
  have hc4r : (-3268966909/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2363521907/10000000000) := cos_encl2 _ (1901/1024) (isub (-3268966909/10000000000) (-2363521907/10000000000) (imul_py (-704450497/2500000000) (-703671707/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-451164921/10000000000) (451164921/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9451684217/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9727288143/10000000000) := sin_encl2 _ (1901/1024) (iadd (9451684217/10000000000) (9727288143/10000000000) (imul_nn (383367301/400000000) (1918957967/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-33124577/2500000000) (33124577/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-3268966909/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2363521907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9451684217/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9727288143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-687215893/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-911261981/10000000000) := imul_px (-687215893/5000000000) (-911261981/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (3644121283/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (32718579/80000000) := imul_nn (3644121283/10000000000) (32718579/80000000) hp4 hs4 (by norm_num)
  have hS4 : (651639459/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2010835107/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5028072291/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-921930023/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (15350282329483402457/640000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (3469465307836107943/144000000000000000) := imul_nn (15350282329483402457/640000000000000000) (3469465307836107943/144000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (84131/16384) (85917/16384) hx5r (by norm_num)
  have hd5 := dtrig _ (2657/512) (893/16384) (by norm_num) hx5
  have hc5r : (820144511/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5075919057/10000000000) := cos_encl2 _ (2657/512) (isub (820144511/2000000000) (5075919057/10000000000) (imul_nn (286556913/625000000) (1147932751/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-484188053/10000000000) (484188053/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-913373767/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4310001721/5000000000) := sin_encl2 _ (2657/512) (iadd (-913373767/1000000000) (-4310001721/5000000000) (imul_py (-8883468151/10000000000) (-8870272961/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-250269519/10000000000) (250269519/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (820144511/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (5075919057/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-913373767/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4310001721/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (339045793/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (464086179/2500000000) := imul_nn (339045793/2500000000) (464086179/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-835088457/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-71269779/250000000) := imul_px (-835088457/2500000000) (-71269779/250000000) hp5 hs5 (by norm_num)
  have hS5 : (2007822631/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3867179823/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-8368426119/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1634627813/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (51267613692995613173/1920000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (7724991775633673473/288000000000000000) := imul_nn (51267613692995613173/1920000000000000000) (7724991775633673473/288000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (102835/65536) (110797/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (1669/1024) (3981/65536) (by norm_num) hx6
  have hc6r : (-1196913441/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (678429/400000000) := cos_encl2 _ (1669/1024) (isub (-1196913441/10000000000) (678429/400000000) (imul_py (-73815139/1250000000) (-147357901/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-606392329/10000000000) (606392329/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9928259943/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5009210181/5000000000) := sin_encl2 _ (1669/1024) (iadd (9928259943/10000000000) (5009210181/5000000000) (imul_nn (996413129/1000000000) (1996509803/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-35871347/10000000000) (35871347/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1196913441/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (678429/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9928259943/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5009210181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-195293779/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (5534777/10000000000) := imul_px (-195293779/5000000000) (5534777/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (2896636253/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3269301027/10000000000) := imul_nn (2896636253/10000000000) (3269301027/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1617235073/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (19363573/50000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2735894933/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-130768409/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55678327094892946327/1920000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3495665423600382469/120000000000000000) := imul_nn (55678327094892946327/1920000000000000000) (3495665423600382469/120000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2027099/524288) (2096037/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (8053/2048) (34469/524288) (by norm_num) hx7
  have hc7r : (-468869277/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-655217427/1000000000) := cos_encl2 _ (8053/2048) (isub (-468869277/625000000) (-655217427/1000000000) (imul_py (-7034642857/10000000000) (-1403887969/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-18690623/400000000) (18690623/400000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-7569794467/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1657364417/2500000000) := sin_encl2 _ (8053/2048) (iadd (-7569794467/10000000000) (-1657364417/2500000000) (imul_py (-1776826523/2500000000) (-7091946043/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-3699907/80000000) (3699907/80000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-468869277/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-655217427/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-7569794467/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1657364417/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1111618319/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1719413361/10000000000) := imul_px (-1111618319/5000000000) (-1719413361/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-2243355081/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-869846987/5000000000) := imul_px (-2243355081/10000000000) (-869846987/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (-121200313/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2153301239/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7715144947/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5008904199/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59499060832058394313/1920000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (44826521314011431939/1440000000000000000) := imul_nn (59499060832058394313/1920000000000000000) (44826521314011431939/1440000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1535207/262144) (1572121/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (6069/1024) (18457/262144) (by norm_num) hx8
  have hc8r : (9102591887/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1202145827/1250000000) := cos_encl2 _ (6069/1024) (isub (9102591887/10000000000) (1202145827/1250000000) (imul_nn (1869653/2000000) (9371493503/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-245673113/10000000000) (245673113/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2074555917/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2820809427/10000000000) := sin_encl2 _ (6069/1024) (iadd (-2074555917/5000000000) (-2820809427/10000000000) (imul_py (-3489284961/10000000000) (-34806363/100000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-659826873/10000000000) (659826873/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (9102591887/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (1202145827/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2074555917/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2820809427/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2179166731/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2621899819/10000000000) := imul_nn (2179166731/10000000000) (2621899819/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1131160143/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-168825927/2500000000) := imul_px (-1131160143/10000000000) (-168825927/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (786582583/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2387600529/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-884630509/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-5684207907/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1790700397/10000000000) (-245807057/5000000000) hM hS8 (by norm_num)
  have e2 := imul_px (-132430415851/10000000000) (-84709500439/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (2179166731/1250000000) (2621899819/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (-18248091/1562500) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (-64225916001/10000000000) := iadd (-18248091/1562500) (-64225916001/10000000000) (iadd (-16777639531/1250000000) (-85201114553/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (23444257757/10000000000) (71485423061/10000000000) hT hS8 (by norm_num)
  have f2 := imul_nx (177631497/1000000000) (3317364409/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (-1131160143/1250000000) (-168825927/312500000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (6382330753/2500000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (15751677847/2000000000) := isub (6382330753/2500000000) (15751677847/2000000000) (isub (5031723337/2500000000) (69709108091/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-983212433/10000000000) (-680989603/10000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-16933624447/10000000000) (-2515945963/2500000000) hT hi8 (by norm_num)
  have hY := iadd (-223960461/125000000) (-2148954691/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6495051841/2000000000) (9812551111/2500000000) hT hr8 (by norm_num)
  have v2 := imul_nx (26379051/1250000000) (212092527/5000000000) hM hi8 (by norm_num)
  have hYI := isub (32051074151/10000000000) (9759793009/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2243628708527/10000000000) (-2222829234483/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2328531901/625000000) (28069010417/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-7353212131/125000000) (-484391551647/10000000000) hw hr8 (by norm_num)
  have g2 := imul_px (-396881823/625000000) (-2515945963/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (-18581471239/312500000) (-48690749761/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (8118814801/10000000000) (14718826667/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (150108482429/10000000000) (126895168539/5000000000) hw hi8 (by norm_num)
  have hZI := isub (-245671522277/10000000000) (-67694827881/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-5880460971/500000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (-60339450661/10000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (862664659/2500000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (30661271623/5000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (60339450661/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_neg (d := (60339450661/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (862664659/2500000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (5/8) (11/16) (21557/1440) (4573923/16777216) (60339450661/10000000000) (862664659/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (28613/1920) ≤ t) (h4 : t ≤ (21557/1440)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28613/1920) ≤ t ∧ t ≤ (21557/1440) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2r : (3305503379555844597/320000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (7471086885674949269/720000000000000000) := imul_nn (3305503379555844597/320000000000000000) (7471086885674949269/720000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4242877/1048576) (4292163/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8335/2048) (24643/1048576) (by norm_num) hx2
  have hc2r : (-3090324857/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1160541719/2000000000) := cos_encl2 _ (8335/2048) (isub (-3090324857/5000000000) (-1160541719/2000000000) (imul_py (-2996253297/5000000000) (-1198170343/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2351789/125000000) (2351789/125000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-15911029/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-786257149/1000000000) := sin_encl2 _ (8335/2048) (iadd (-15911029/19531250) (-786257149/1000000000) (imul_py (-500350911/625000000) (-4001701881/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-8802017/625000000) (8802017/625000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3090324857/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1160541719/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-15911029/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-786257149/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-479718129/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3450310371/10000000000) := imul_px (-479718129/1250000000) (-3450310371/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-5058365603/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1168777973/2500000000) := imul_px (-5058365603/10000000000) (-1168777973/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (770281871/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6549689629/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5058365603/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1168777973/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp23 rp24 h1 h2
  have hx3r : (15717296707816982057/960000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (23682785106837611443/1440000000000000000) := imul_nn (15717296707816982057/960000000000000000) (23682785106837611443/1440000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1995197/524288) (2034243/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (3935/1024) (19523/524288) (by norm_num) hx3
  have hc3r : (-7881034269/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7395287779/10000000000) := cos_encl2 _ (3935/1024) (isub (-7881034269/10000000000) (-7395287779/10000000000) (imul_py (-1910202431/2500000000) (-1908878081/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-48044909/2000000000) (48044909/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-841965703/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-154055219/250000000) := sin_encl2 _ (3935/1024) (iadd (-841965703/1250000000) (-154055219/250000000) (imul_py (-6451203513/10000000000) (-6446730871/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-284522111/10000000000) (284522111/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7881034269/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7395287779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-841965703/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-154055219/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3703074969/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3244247661/10000000000) := imul_px (-3703074969/10000000000) (-3244247661/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-3164926849/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-675826687/2500000000) := imul_px (-3164926849/10000000000) (-675826687/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (2459179999/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (206590123/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-2055823113/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-92230233/125000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp25 rp26 h1 h2
  have hx4r : (6611006759116124209/320000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1494217377134032723/72000000000000000) := imul_nn (6611006759116124209/320000000000000000) (1494217377134032723/72000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (948659/524288) (997965/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1901/1024) (24653/524288) (by norm_num) hx4
  have hc4r : (-3268966909/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2363521907/10000000000) := cos_encl2 _ (1901/1024) (isub (-3268966909/10000000000) (-2363521907/10000000000) (imul_py (-704450497/2500000000) (-703671707/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-451164921/10000000000) (451164921/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9451684217/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9727288143/10000000000) := sin_encl2 _ (1901/1024) (iadd (9451684217/10000000000) (9727288143/10000000000) (imul_nn (383367301/400000000) (1918957967/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-33124577/2500000000) (33124577/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-3268966909/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2363521907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9451684217/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9727288143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1260359617/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-835630817/10000000000) := imul_px (-1260359617/10000000000) (-835630817/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (52213649/156250000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3750383989/10000000000) := imul_nn (52213649/156250000) (3750383989/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (599410191/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2469811151/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1220404729/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-3628034651/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp27 rp28 h1 h2
  have hx5r : (15350282329483402457/640000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (3469465307836107943/144000000000000000) := imul_nn (15350282329483402457/640000000000000000) (3469465307836107943/144000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (84131/16384) (85917/16384) hx5r (by norm_num)
  have hd5 := dtrig _ (2657/512) (893/16384) (by norm_num) hx5
  have hc5r : (820144511/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5075919057/10000000000) := cos_encl2 _ (2657/512) (isub (820144511/2000000000) (5075919057/10000000000) (imul_nn (286556913/625000000) (1147932751/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-484188053/10000000000) (484188053/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-913373767/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4310001721/5000000000) := sin_encl2 _ (2657/512) (iadd (-913373767/1000000000) (-4310001721/5000000000) (imul_py (-8883468151/10000000000) (-8870272961/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-250269519/10000000000) (250269519/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (820144511/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (5075919057/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-913373767/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4310001721/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (613200693/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (83934991/500000000) := imul_nn (613200693/5000000000) (83934991/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-3020695091/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1288990419/5000000000) := imul_px (-3020695091/10000000000) (-1288990419/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (303152721/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4148510971/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7902314007/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-6206015489/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp29 rp30 h1 h2
  have hx6r : (51267613692995613173/1920000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (7724991775633673473/288000000000000000) := imul_nn (51267613692995613173/1920000000000000000) (7724991775633673473/288000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (102835/65536) (110797/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (1669/1024) (3981/65536) (by norm_num) hx6
  have hc6r : (-1196913441/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (678429/400000000) := cos_encl2 _ (1669/1024) (isub (-1196913441/10000000000) (678429/400000000) (imul_py (-73815139/1250000000) (-147357901/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-606392329/10000000000) (606392329/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9928259943/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5009210181/5000000000) := sin_encl2 _ (1669/1024) (iadd (9928259943/10000000000) (5009210181/5000000000) (imul_nn (996413129/1000000000) (1996509803/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-35871347/10000000000) (35871347/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1196913441/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (678429/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9928259943/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5009210181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-17460393/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (4948411/10000000000) := imul_px (-17460393/500000000) (4948411/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1294879753/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1461472073/5000000000) := imul_nn (1294879753/5000000000) (1461472073/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (519003477/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2076729691/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5312554501/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3283071343/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp31 rp32 h1 h2
  have hx7r : (55678327094892946327/1920000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3495665423600382469/120000000000000000) := imul_nn (55678327094892946327/1920000000000000000) (3495665423600382469/120000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2027099/524288) (2096037/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (8053/2048) (34469/524288) (by norm_num) hx7
  have hc7r : (-468869277/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-655217427/1000000000) := cos_encl2 _ (8053/2048) (isub (-468869277/625000000) (-655217427/1000000000) (imul_py (-7034642857/10000000000) (-1403887969/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-18690623/400000000) (18690623/400000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-7569794467/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1657364417/2500000000) := sin_encl2 _ (8053/2048) (iadd (-7569794467/10000000000) (-1657364417/2500000000) (imul_py (-1776826523/2500000000) (-7091946043/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-3699907/80000000) (3699907/80000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-468869277/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-655217427/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-7569794467/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1657364417/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1968643647/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-152251519/1000000000) := imul_px (-1968643647/10000000000) (-152251519/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (-397291647/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1540473373/10000000000) := imul_px (-397291647/2000000000) (-1540473373/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (107370261/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (41108503/156250000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-57023537/78125000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1205886179/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-41108503/500000000) (-5368513/2000000000) hM hS7 (by norm_num)
  have e2 := imul_px (-10926723441/1000000000) (-35941688791/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (-13780505529/10000000000) (-1065760633/1000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (-123869909999/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (-82567826477/10000000000) := iadd (-123869909999/10000000000) (-82567826477/10000000000) (iadd (-11008940447/1000000000) (-71910220147/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (800048249/5000000000) (9846399991/2500000000) hT hS7 (by norm_num)
  have f2 := imul_nx (1205886179/10000000000) (57023537/250000000) hM hI7 (by norm_num)
  have f3 := icmul (-2781041529/2000000000) (-10783313611/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (10102468629/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (5208492143/1000000000) := isub (10102468629/10000000000) (5208492143/1000000000) (isub (-340422491/5000000000) (7635942757/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (380628797/10000000000) (30760057/500000000) hM hr7 (by norm_num)
  have u2 := imul_px (-1189502227/400000000) (-22957064907/10000000000) hT hi7 (by norm_num)
  have hY := iadd (-14678463439/5000000000) (-22341863767/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-29470868819/10000000000) (-11344720607/5000000000) hT hr7 (by norm_num)
  have v2 := imul_nx (385118343/10000000000) (620768199/10000000000) hM hi7 (by norm_num)
  have hYI := isub (-15045818509/5000000000) (-23074559557/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2243394333527/10000000000) (-2222594859483/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (28613/5120) (14970138889/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (338393443477/10000000000) (220822200121/5000000000) hw hr7 (by norm_num)
  have g2 := imul_px (-7434388919/5000000000) (-430444967/500000000) hwi hi7 (by norm_num)
  have hZ := iadd (323524665639/10000000000) (216517750451/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1473543441/1000000000) (-1701708091/2000000000) hwi hr7 (by norm_num)
  have g4 := imul_nx (17119241/500000) (445640914819/10000000000) hw hi7 (by norm_num)
  have hZI := isub (-460376349229/10000000000) (-70178672091/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-54423747001/5000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (-62734178503/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8079538791/5000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (62953438029/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (62734178503/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_neg (d := (62734178503/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (8079538791/5000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (11/16) (3/4) (21557/1440) (4402661/16777216) (62734178503/10000000000) (8079538791/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (147/10) ≤ t) (h4 : t ≤ (85061/5760)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/10) ≤ t ∧ t ≤ (85061/5760) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2r : (50946317771087529/5000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (29479896162842550437/2880000000000000000) := imul_nn (50946317771087529/5000000000000000) (29479896162842550437/2880000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4095819/1048576) (4145333/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (503/128) (24757/1048576) (by norm_num) hx2
  have hc2r : (-7219372021/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1720652463/2500000000) := cos_encl2 _ (503/128) (isub (-7219372021/10000000000) (-1720652463/2500000000) (imul_py (-110187089/156250000) (-7050008177/10000000000) pt33.1 hd2.1 (by norm_num)) (imul_nx (-6695933/400000000) (6695933/400000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-3628304209/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-216301139/312500000) := sin_encl2 _ (503/128) (iadd (-3628304209/5000000000) (-216301139/312500000) (imul_py (-7090110507/10000000000) (-7088134359/10000000000) pt33.2 hd2.1 (by norm_num)) (imul_nx (-166497911/10000000000) (166497911/10000000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7219372021/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1720652463/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-3628304209/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-216301139/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4292665441/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-979729483/2500000000) := imul_px (-4292665441/10000000000) (-979729483/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-4314806341/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-492642431/1250000000) := imul_px (-4314806341/10000000000) (-492642431/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (5707334559/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1520270517/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-4314806341/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-492642431/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3r : (80748003217037583/5000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (93449059886473723939/5760000000000000000) := imul_nn (80748003217037583/5000000000000000) (93449059886473723939/5760000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (3756845/1048576) (3835091/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (3707/1024) (39123/1048576) (by norm_num) hx3
  have hc3r : (-4524278533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1739754057/2000000000) := cos_encl2 _ (3707/1024) (isub (-4524278533/5000000000) (-1739754057/2000000000) (imul_py (-4438376483/5000000000) (-1774114877/2000000000) pt36.1 hd3.1 (by norm_num)) (imul_nx (-1718041/100000000) (1718041/100000000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-4935896407/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-533787173/1250000000) := sin_encl2 _ (3707/1024) (iadd (-4935896407/10000000000) (-533787173/1250000000) (imul_py (-184187977/400000000) (-2300747183/5000000000) pt36.2 hd3.1 (by norm_num)) (imul_nx (-165598491/5000000000) (165598491/5000000000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4524278533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1739754057/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-4935896407/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-533787173/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-992381261/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-111338837/312500000) := imul_px (-992381261/2500000000) (-111338837/312500000) hp3 hc3 (by norm_num)
  have hi3 : (-270666973/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-109314289/625000000) := imul_px (-270666973/1250000000) (-109314289/625000000) hp3 hs3 (by norm_num)
  have hS3 : (347561903/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (629559821/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-51841137/80000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-711271009/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4r : (101892635542243413/5000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (5895979232564733379/288000000000000000) := imul_nn (101892635542243413/5000000000000000) (5895979232564733379/288000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (801515/524288) (850709/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (3227/2048) (24597/524288) (by norm_num) hx4
  have hc4r : (-64752177/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (105081563/2500000000) := cos_encl2 _ (3227/2048) (isub (-64752177/1250000000) (105081563/2500000000) (imul_py (-1954899/400000000) (-48818689/10000000000) pt39.1 hd4.1 (by norm_num)) (imul_px (-469144941/10000000000) (469144941/10000000000) pt39.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9986582737/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10002173429/10000000000) := sin_encl2 _ (3227/2048) (iadd (9986582737/10000000000) (10002173429/10000000000) (imul_nn (1248609449/1250000000) (4999940287/5000000000) pt39.2 hd4.1 (by norm_num)) (imul_nx (-458571/2000000000) (458571/2000000000) pt39.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-64752177/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (105081563/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9986582737/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10002173429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-22893361/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (18575979/1250000000) := imul_px (-22893361/1250000000) (18575979/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (3237747489/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (44203797/125000000) := imul_nn (3237747489/10000000000) (44203797/125000000) hp4 hs4 (by norm_num)
  have hS4 : (1554662627/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (666711779/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-810598659/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-269233039/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp43 rp44 h1 h2
  have hx5r : (236587373127675549/10000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (13690039826963268439/576000000000000000) := imul_nn (236587373127675549/10000000000000000) (13690039826963268439/576000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2521395/524288) (2578637/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (9961/2048) (28621/524288) (by norm_num) hx5
  have hc5r : (483062063/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (409537921/2000000000) := cos_encl2 _ (9961/2048) (isub (483062063/5000000000) (409537921/2000000000) (imul_nn (1505783347/10000000000) (94251899/625000000) pt42.1 hd5.1 (by norm_num)) (imul_nx (-539659221/10000000000) (539659221/10000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9967962007/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2447146127/2500000000) := sin_encl2 _ (9961/2048) (iadd (-9967962007/10000000000) (-2447146127/2500000000) (imul_py (-617852393/625000000) (-9870908227/10000000000) pt42.2 hd5.1 (by norm_num)) (imul_px (-82323719/10000000000) (82323719/10000000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (483062063/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (409537921/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9967962007/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2447146127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (52257607/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (38275143/625000000) := imul_nn (52257607/2000000000) (38275143/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-93159913/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2647320307/10000000000) := imul_px (-93159913/312500000) (-2647320307/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (907975331/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (819812351/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1555877963/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-4801184619/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp46 rp47 h1 h2
  have hx6r : (263388641976386787/10000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (30481770442416658129/1152000000000000000) := imul_nn (263388641976386787/10000000000000000) (30481770442416658129/1152000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (632327/524288) (695801/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1297/1024) (31737/524288) (by norm_num) hx6
  have hc6r : (2412218947/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3572793421/10000000000) := cos_encl2 _ (1297/1024) (isub (2412218947/10000000000) (3572793421/10000000000) (imul_nn (11678759/39062500) (187203129/625000000) pt45.1 hd6.1 (by norm_num)) (imul_px (-577543357/10000000000) (577543357/10000000000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9342091091/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4861098771/5000000000) := sin_encl2 _ (1297/1024) (iadd (9342091091/10000000000) (4861098771/5000000000) (imul_nn (2380851033/2500000000) (9540884501/10000000000) pt45.2 hd6.1 (by norm_num)) (imul_px (-181313041/10000000000) (181313041/10000000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2412218947/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3572793421/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9342091091/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4861098771/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (112511937/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (931954477/10000000000) := imul_nn (112511937/2000000000) (931954477/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (68084147/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (253601159/1000000000) := imul_nn (68084147/312500000) (253601159/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (2378510347/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4211203881/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1011204787/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2265173029/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7r : (286048791910993713/10000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13793421932405814037/480000000000000000) := imul_nn (286048791910993713/10000000000000000) (13793421932405814037/480000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3640797/1048576) (3779107/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3623/1024) (69155/1048576) (by norm_num) hx7
  have hc7r : (-592431499/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178989069/200000000) := cos_encl2 _ (3623/1024) (isub (-592431499/625000000) (-178989069/200000000) (imul_py (-9224209077/10000000000) (-9204148357/10000000000) pt48.1 hd7.1 (by norm_num)) (imul_nx (-254694907/10000000000) (254694907/10000000000) pt48.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-4470209569/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3245112797/10000000000) := sin_encl2 _ (3623/1024) (iadd (-4470209569/10000000000) (-3245112797/10000000000) (imul_py (-482732569/1250000000) (-1926730907/5000000000) pt48.2 hd7.1 (by norm_num)) (imul_nx (-608349017/10000000000) (608349017/10000000000) pt48.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-592431499/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-178989069/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-4470209569/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3245112797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-2202596149/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-920712579/5000000000) := imul_px (-2202596149/10000000000) (-920712579/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1038734689/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-667709193/10000000000) := imul_px (-1038734689/10000000000) (-667709193/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (87957099/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2369778723/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5083553837/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1466441111/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1548563/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp52 rp53 h1 h2
  have hx8r : (305677906626798447/10000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (176879376976904319347/5760000000000000000) := imul_nn (305677906626798447/10000000000000000) (176879376976904319347/5760000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5699059/1048576) (5846541/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (11275/2048) (73741/1048576) (by norm_num) hx8
  have hc8r : (206668331/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7617977143/10000000000) := cos_encl2 _ (11275/2048) (isub (206668331/312500000) (7617977143/10000000000) (imul_nn (3553436581/5000000000) (7124490573/10000000000) pt51.1 hd8.1 (by norm_num)) (imul_nx (-49348657/1000000000) (49348657/1000000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-234945857/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3249428541/5000000000) := sin_encl2 _ (11275/2048) (iadd (-234945857/312500000) (-3249428541/5000000000) (imul_py (-438577397/625000000) (-3499943077/5000000000) pt51.2 hd8.1 (by norm_num)) (imul_px (-31314317/625000000) (31314317/625000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (206668331/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7617977143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-234945857/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3249428541/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1220851633/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1601483691/10000000000) := imul_nn (1220851633/10000000000) (1601483691/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-98782643/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1199709131/10000000000) := imul_px (-98782643/625000000) (-1199709131/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1396765831/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1985631207/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-53312609/80000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-4132591353/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-248203901/2500000000) (-261893593/10000000000) hM hS8 (by norm_num)
  have e2 := imul_px (-6150748473/625000000) (-60749092889/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (1220851633/1250000000) (1601483691/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (-22409494527/2500000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (-24099558477/5000000000) := iadd (-22409494527/2500000000) (-24099558477/5000000000) (iadd (-24851197793/2500000000) (-30505493241/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4106491543/2000000000) (5864575559/1000000000) hT hS8 (by norm_num)
  have f2 := imul_nx (387430439/5000000000) (208252379/1250000000) hM hI8 (by norm_num)
  have f3 := icmul (-98782643/78125000) (-1199709131/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (28464111731/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (8814384127/1250000000) := isub (28464111731/10000000000) (8814384127/1250000000) (isub (18866438683/10000000000) (7233861839/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-400370923/10000000000) (-228909681/10000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-2917552221/1250000000) (-705428969/400000000) hT hi8 (by norm_num)
  have hY := iadd (-23740788691/10000000000) (-8932316953/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3589303801/2000000000) (11824983007/5000000000) hT hr8 (by norm_num)
  have v2 := imul_nx (112472731/5000000000) (98782643/2500000000) hM hi8 (by norm_num)
  have hYI := isub (17551388433/10000000000) (2928127569/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-13/64) (-9/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2182832067721/10000000000) (-345969/1600) hm hsq (by norm_num)
  have hwi := imul_nn (147/20) (46148546007/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-69915399133/2000000000) (-52797102327/2000000000) hw hr8 (by norm_num)
  have g2 := imul_px (-2917552221/2000000000) (-275558191/312500000) hwi hi8 (by norm_num)
  have hZ := iadd (-36416475677/1000000000) (-272803373747/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4486629751/5000000000) (14781228759/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (129706927607/5000000000) (1725007367/50000000) hw hi8 (by norm_num)
  have hZI := isub (-168014106949/5000000000) (-48926525291/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-84499044039/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (-39170424417/10000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (331282689/250000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (2367644891/400000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (39170424417/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_neg (d := (39170424417/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (331282689/250000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (3/4) (13/16) (85061/5760) (1763489/8388608) (39170424417/10000000000) (331282689/250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (147/10) ≤ t) (h4 : t ≤ (85061/5760)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/10) ≤ t ∧ t ≤ (85061/5760) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp54 rp55 h1 h2
  have hx2r : (50946317771087529/5000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (29479896162842550437/2880000000000000000) := imul_nn (50946317771087529/5000000000000000) (29479896162842550437/2880000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4095819/1048576) (4145333/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (503/128) (24757/1048576) (by norm_num) hx2
  have hc2r : (-7219372021/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1720652463/2500000000) := cos_encl2 _ (503/128) (isub (-7219372021/10000000000) (-1720652463/2500000000) (imul_py (-110187089/156250000) (-7050008177/10000000000) pt33.1 hd2.1 (by norm_num)) (imul_nx (-6695933/400000000) (6695933/400000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-3628304209/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-216301139/312500000) := sin_encl2 _ (503/128) (iadd (-3628304209/5000000000) (-216301139/312500000) (imul_py (-7090110507/10000000000) (-7088134359/10000000000) pt33.2 hd2.1 (by norm_num)) (imul_nx (-166497911/10000000000) (166497911/10000000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7219372021/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1720652463/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-3628304209/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-216301139/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4110670501/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1876384223/5000000000) := imul_px (-4110670501/10000000000) (-1876384223/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-4131872699/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1887023921/5000000000) := imul_px (-4131872699/10000000000) (-1887023921/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (5889329499/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3123615777/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-4131872699/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1887023921/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp56 rp57 h1 h2
  have hx3r : (80748003217037583/5000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (93449059886473723939/5760000000000000000) := imul_nn (80748003217037583/5000000000000000) (93449059886473723939/5760000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (3756845/1048576) (3835091/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (3707/1024) (39123/1048576) (by norm_num) hx3
  have hc3r : (-4524278533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1739754057/2000000000) := cos_encl2 _ (3707/1024) (isub (-4524278533/5000000000) (-1739754057/2000000000) (imul_py (-4438376483/5000000000) (-1774114877/2000000000) pt36.1 hd3.1 (by norm_num)) (imul_nx (-1718041/100000000) (1718041/100000000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-4935896407/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-533787173/1250000000) := sin_encl2 _ (3707/1024) (iadd (-4935896407/10000000000) (-533787173/1250000000) (imul_py (-184187977/400000000) (-2300747183/5000000000) pt36.2 hd3.1 (by norm_num)) (imul_nx (-165598491/5000000000) (165598491/5000000000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4524278533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1739754057/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-4935896407/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-533787173/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-370611117/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-332641629/1000000000) := imul_px (-370611117/1000000000) (-332641629/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1010823089/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1632964927/10000000000) := imul_px (-1010823089/5000000000) (-1632964927/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2183218329/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (91275477/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-6153518877/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-5407012769/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp58 rp59 h1 h2
  have hx4r : (101892635542243413/5000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (5895979232564733379/288000000000000000) := imul_nn (101892635542243413/5000000000000000) (5895979232564733379/288000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (801515/524288) (850709/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (3227/2048) (24597/524288) (by norm_num) hx4
  have hc4r : (-64752177/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (105081563/2500000000) := cos_encl2 _ (3227/2048) (isub (-64752177/1250000000) (105081563/2500000000) (imul_py (-1954899/400000000) (-48818689/10000000000) pt39.1 hd4.1 (by norm_num)) (imul_px (-469144941/10000000000) (469144941/10000000000) pt39.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9986582737/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10002173429/10000000000) := sin_encl2 _ (3227/2048) (iadd (9986582737/10000000000) (10002173429/10000000000) (imul_nn (1248609449/1250000000) (4999940287/5000000000) pt39.2 hd4.1 (by norm_num)) (imul_nx (-458571/2000000000) (458571/2000000000) pt39.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-64752177/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (105081563/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9986582737/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10002173429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-41986613/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (27254799/2000000000) := imul_px (-41986613/2500000000) (27254799/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1484513763/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (25942441/80000000) := imul_nn (1484513763/5000000000) (25942441/80000000) hp4 hs4 (by norm_num)
  have hS4 : (2015271877/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3057089259/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3184491351/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-541051911/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp60 rp61 h1 h2
  have hx5r : (236587373127675549/10000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (13690039826963268439/576000000000000000) := imul_nn (236587373127675549/10000000000000000) (13690039826963268439/576000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2521395/524288) (2578637/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (9961/2048) (28621/524288) (by norm_num) hx5
  have hc5r : (483062063/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (409537921/2000000000) := cos_encl2 _ (9961/2048) (isub (483062063/5000000000) (409537921/2000000000) (imul_nn (1505783347/10000000000) (94251899/625000000) pt42.1 hd5.1 (by norm_num)) (imul_nx (-539659221/10000000000) (539659221/10000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9967962007/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2447146127/2500000000) := sin_encl2 _ (9961/2048) (iadd (-9967962007/10000000000) (-2447146127/2500000000) (imul_py (-617852393/625000000) (-9870908227/10000000000) pt42.2 hd5.1 (by norm_num)) (imul_px (-82323719/10000000000) (82323719/10000000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (483062063/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (409537921/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9967962007/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2447146127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (29535473/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (69224721/1250000000) := imul_nn (29535473/1250000000) (69224721/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-67395897/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-95759281/400000000) := imul_px (-67395897/250000000) (-95759281/400000000) hp5 hs5 (by norm_num)
  have hS5 : (2251555661/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3610887027/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-5880327231/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-4558189669/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp62 rp63 h1 h2
  have hx6r : (263388641976386787/10000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (30481770442416658129/1152000000000000000) := imul_nn (263388641976386787/10000000000000000) (30481770442416658129/1152000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (632327/524288) (695801/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1297/1024) (31737/524288) (by norm_num) hx6
  have hc6r : (2412218947/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3572793421/10000000000) := cos_encl2 _ (1297/1024) (isub (2412218947/10000000000) (3572793421/10000000000) (imul_nn (11678759/39062500) (187203129/625000000) pt45.1 hd6.1 (by norm_num)) (imul_px (-577543357/10000000000) (577543357/10000000000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9342091091/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4861098771/5000000000) := sin_encl2 _ (1297/1024) (iadd (9342091091/10000000000) (4861098771/5000000000) (imul_nn (2380851033/2500000000) (9540884501/10000000000) pt45.2 hd6.1 (by norm_num)) (imul_px (-181313041/10000000000) (181313041/10000000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2412218947/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3572793421/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9342091091/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4861098771/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (502960657/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (41661063/500000000) := imul_nn (502960657/10000000000) (41661063/500000000) hp6 hc6 (by norm_num)
  have hi6 : (389575273/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (226734119/1000000000) := imul_nn (389575273/2000000000) (226734119/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (1377258159/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4444108287/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1966225433/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2290848479/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7r : (286048791910993713/10000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13793421932405814037/480000000000000000) := imul_nn (286048791910993713/10000000000000000) (13793421932405814037/480000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3640797/1048576) (3779107/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3623/1024) (69155/1048576) (by norm_num) hx7
  have hc7r : (-592431499/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178989069/200000000) := cos_encl2 _ (3623/1024) (isub (-592431499/625000000) (-178989069/200000000) (imul_py (-9224209077/10000000000) (-9204148357/10000000000) pt48.1 hd7.1 (by norm_num)) (imul_nx (-254694907/10000000000) (254694907/10000000000) pt48.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-4470209569/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3245112797/10000000000) := sin_encl2 _ (3623/1024) (iadd (-4470209569/10000000000) (-3245112797/10000000000) (imul_py (-482732569/1250000000) (-1926730907/5000000000) pt48.2 hd7.1 (by norm_num)) (imul_nx (-608349017/10000000000) (608349017/10000000000) pt48.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-592431499/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-178989069/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-4470209569/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3245112797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-3120587/16000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1630554809/10000000000) := imul_px (-3120587/16000000) (-1630554809/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-919784469/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-591246639/10000000000) := imul_px (-919784469/10000000000) (-591246639/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (804149443/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1406776739/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-970447067/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1441047559/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-263770639/5000000000) (-2512967/250000000) hM hS7 (by norm_num)
  have e2 := imul_px (-71655553791/10000000000) (-21183399117/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (-21844109/16000000) (-11413883663/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (-42917831597/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (-53881200577/10000000000) := iadd (-42917831597/5000000000) (-53881200577/10000000000) (iadd (-72183095069/10000000000) (-21233658457/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2955249203/2500000000) (1038731217/250000000) hT hS7 (by norm_num)
  have f2 := imul_nx (360261889/10000000000) (454897063/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (-6438491283/10000000000) (-4138726473/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (15049929159/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (23813739037/5000000000) := isub (15049929159/10000000000) (23813739037/5000000000) (isub (5455601343/5000000000) (41188986791/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (203819351/10000000000) (36569379/1000000000) hM hr7 (by norm_num)
  have u2 := imul_px (-13582949083/10000000000) (-8691325593/10000000000) hT hi7 (by norm_num)
  have hY := iadd (-3344782433/2500000000) (-8325631803/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7200527637/2500000000) (-5992288923/2500000000) hT hr7 (by norm_num)
  have v2 := imul_nx (73905829/10000000000) (43114897/2500000000) hM hi7 (by norm_num)
  have hYI := isub (-3621821267/1250000000) (-24043061521/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-21/128) (-13/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2182441442721/10000000000) (-691813/3200) hm hsq (by norm_num)
  have hwi := imul_nn (147/16) (110756510417/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (352512191899/10000000000) (106414037413/2500000000) hw hr7 (by norm_num)
  have g2 := imul_px (-10187211813/10000000000) (-1086415699/2000000000) hwi hi7 (by norm_num)
  have hZ := iadd (171162490043/5000000000) (420224071157/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-21601582911/10000000000) (-14980722307/10000000000) hwi hr7 (by norm_num)
  have g4 := imul_nx (31955633677/2500000000) (12546098397/625000000) hw hi7 (by norm_num)
  have hZI := isub (-222339157263/10000000000) (-28560651403/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-9699693739/1250000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (-42188968197/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (24424565189/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (60414724369/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (42188968197/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_neg (d := (42188968197/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (24424565189/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (13/16) (7/8) (85061/5760) (1726029/8388608) (42188968197/10000000000) (24424565189/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (85061/5760) ≤ t) (h4 : t ≤ (8545/576)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (85061/5760) ≤ t ∧ t ≤ (8545/576) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2r : (3275544018085016103/320000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (592294265789232653/57600000000000000) := imul_nn (3275544018085016103/320000000000000000) (592294265789232653/57600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4144439/1048576) (4193993/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8143/2048) (24777/1048576) (by norm_num) hx2
  have hc2r : (-6890699171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6538664161/10000000000) := cos_encl2 _ (8143/2048) (isub (-6890699171/10000000000) (-6538664161/10000000000) (imul_py (-839452383/1250000000) (-1678436067/2500000000) pt66.1 hd2.1 (by norm_num)) (imul_nx (-175080107/10000000000) (175080107/10000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7568169133/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7248731371/10000000000) := sin_encl2 _ (8143/2048) (iadd (-7568169133/10000000000) (-7248731371/10000000000) (imul_py (-7409484503/10000000000) (-7407416001/10000000000) pt66.2 hd2.1 (by norm_num)) (imul_nx (-15868463/1000000000) (15868463/1000000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-6890699171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6538664161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7568169133/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7248731371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4097235343/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-186153863/500000000) := imul_px (-4097235343/10000000000) (-186153863/500000000) hp2 hc2 (by norm_num)
  have hi2 : (-9000123/20000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4127385391/10000000000) := imul_px (-9000123/20000000) (-4127385391/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (5902764657/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (313846137/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-9000123/20000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4127385391/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3r : (46724529943159413929/2880000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1877528401335319291/115200000000000000) := imul_nn (46724529943159413929/2880000000000000000) (1877528401335319291/115200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (3834695/1048576) (3912889/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (3783/1024) (39097/1048576) (by norm_num) hx3
  have hc3r : (-8706633781/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2077299727/2500000000) := cos_encl2 _ (3783/1024) (isub (-8706633781/10000000000) (-2077299727/2500000000) (imul_py (-4255437183/5000000000) (-8504958323/10000000000) pt67.1 hd3.1 (by norm_num)) (imul_nx (-39151883/2000000000) (39151883/2000000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-5567574561/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232313859/2500000000) := sin_encl2 _ (3783/1024) (iadd (-5567574561/10000000000) (-1232313859/2500000000) (imul_py (-5250239761/10000000000) (-1311647559/2500000000) pt67.2 hd3.1 (by norm_num)) (imul_nx (-793337/25000000) (793337/25000000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8706633781/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2077299727/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-5567574561/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1232313859/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1909763103/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3403282119/10000000000) := imul_px (-1909763103/5000000000) (-3403282119/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1221223809/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2018924697/10000000000) := imul_px (-1221223809/5000000000) (-2018924697/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2083238451/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2873640621/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-3471254559/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-768288761/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4r : (19653264108523281073/960000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (118458853157770651/5760000000000000) := imul_nn (19653264108523281073/960000000000000000) (118458853157770651/5760000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1701411/1048576) (1799645/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3419/2048) (49117/1048576) (by norm_num) hx4
  have hc4r : (-362728343/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2070217/40000000) := cos_encl2 _ (3419/2048) (isub (-362728343/2500000000) (-2070217/40000000) (imul_py (-492386997/5000000000) (-245923407/2500000000) pt68.1 hd4.1 (by norm_num)) (imul_px (-233069689/5000000000) (233069689/5000000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4947173551/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1249690161/1250000000) := sin_encl2 _ (3419/2048) (iadd (4947173551/5000000000) (1249690161/1250000000) (imul_nn (9940475513/10000000000) (9951392877/10000000000) pt68.2 hd4.1 (by norm_num)) (imul_nx (-46128411/10000000000) (46128411/10000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-362728343/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2070217/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4947173551/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1249690161/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-10259511/200000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-167796133/10000000000) := imul_px (-10259511/200000000) (-167796133/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (3207843797/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3534658979/10000000000) := imul_nn (3207843797/10000000000) (3534658979/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1570262901/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (338230561/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3734665321/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2611651109/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2268697/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp43 rp44 h1 h2
  have hx5r : (45633466089825872729/1920000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (275052939235139791/11520000000000000) := imul_nn (45633466089825872729/1920000000000000000) (275052939235139791/11520000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2578325/524288) (2635371/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (10183/2048) (28523/524288) (by norm_num) hx5
  have hc5r : (509772341/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (96701519/312500000) := cos_encl2 _ (10183/2048) (isub (509772341/2500000000) (96701519/312500000) (imul_nn (51297367/200000000) (1284334811/5000000000) pt69.1 hd5.1 (by norm_num)) (imul_nx (-262889493/5000000000) (262889493/5000000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4902105921/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9510421547/10000000000) := sin_encl2 _ (10183/2048) (iadd (-4902105921/5000000000) (-9510421547/10000000000) (imul_py (-2416116931/2500000000) (-1930033133/2000000000) pt69.2 hd5.1 (by norm_num)) (imul_px (-69872059/5000000000) (69872059/5000000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (509772341/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (96701519/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4902105921/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9510421547/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (68933903/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (925456379/10000000000) := imul_nn (68933903/1250000000) (925456379/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1466072237/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2572091201/10000000000) := imul_px (-1466072237/5000000000) (-2572091201/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16973873/80000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3631300867/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1333361959/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-518374231/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3912657/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp46 rp47 h1 h2
  have hx6r : (152408852211928139381/5760000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (612423386582453401/23040000000000000) := imul_nn (152408852211928139381/5760000000000000000) (612423386582453401/23040000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (173949/131072) (189827/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (1421/1024) (7939/131072) (by norm_num) hx6
  have hc6r : (1221883571/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (19330951/80000000) := cos_encl2 _ (1421/1024) (isub (1221883571/10000000000) (19330951/80000000) (imul_nn (363491247/2000000000) (1820796211/10000000000) pt70.1 hd6.1 (by norm_num)) (imul_px (-74446583/1250000000) (74446583/1250000000) pt70.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1940903171/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1242890387/1250000000) := sin_encl2 _ (1421/1024) (iadd (1940903171/2000000000) (1242890387/1250000000) (imul_nn (9814801051/10000000000) (98328379/100000000) pt70.2 hd6.1 (by norm_num)) (imul_px (-27571299/2500000000) (27571299/2500000000) pt70.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1221883571/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (19330951/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1940903171/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1242890387/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (284958559/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (315151973/5000000000) := imul_nn (284958559/10000000000) (315151973/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (22632147/100000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (648409871/2500000000) := imul_nn (22632147/100000000) (648409871/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (601673171/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4261604813/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-880719019/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1295051413/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3452053/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7r : (165521063188714532119/5760000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (277130037061421053/9600000000000000) := imul_nn (165521063188714532119/5760000000000000000) (277130037061421053/9600000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3778597/1048576) (3916763/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (7515/2048) (69083/1048576) (by norm_num) hx7
  have hc7r : (-897079621/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8288385661/10000000000) := cos_encl2 _ (7515/2048) (isub (-897079621/1000000000) (-8288385661/10000000000) (imul_py (-4319482677/5000000000) (-8620216517/10000000000) pt71.1 hd7.1 (by norm_num)) (imul_nx (-41478857/1250000000) (41478857/1250000000) pt71.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-2802925669/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4456603953/10000000000) := sin_encl2 _ (7515/2048) (iadd (-2802925669/5000000000) (-4456603953/10000000000) (imul_py (-5036693123/10000000000) (-628220271/1250000000) pt71.2 hd7.1 (by norm_num)) (imul_nx (-113831643/2000000000) (113831643/2000000000) pt71.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-897079621/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-8288385661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-2802925669/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4456603953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-416905609/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-106587807/625000000) := imul_px (-416905609/2000000000) (-106587807/625000000) hp7 hc7 (by norm_num)
  have hi7 : (-651310879/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-458491833/5000000000) := imul_px (-651310879/5000000000) (-458491833/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (322164639/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2556199901/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5706216853/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-876771623/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-79881247/1250000000) (-60405869/10000000000) hM hS7 (by norm_num)
  have e2 := imul_px (-1058151541/125000000) (-6473877693/1250000000) hT hI7 (by norm_num)
  have e3 := icmul (-2918339263/2000000000) (-746114649/625000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (-99882869571/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (-63789261797/10000000000) := iadd (-99882869571/10000000000) (-63789261797/10000000000) (iadd (-10661396657/1250000000) (-51851427413/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1189394373/2500000000) (18960701523/5000000000) hT hS7 (by norm_num)
  have f2 := imul_nx (657578717/10000000000) (713277107/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (-4559176153/5000000000) (-3209442831/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (487495447/500000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (9276435327/2000000000) := isub (487495447/500000000) (9276435327/2000000000) (isub (1665511639/5000000000) (37263824329/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (13/16) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (319763421/10000000000) (130283003/2500000000) hM hr7 (by norm_num)
  have u2 := imul_px (-241556053/125000000) (-13541588127/10000000000) hT hi7 (by norm_num)
  have hY := iadd (-19004720819/10000000000) (-2604091223/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-30924118307/10000000000) (-25184626253/10000000000) hT hr7 (by norm_num)
  have v2 := imul_nx (171934437/10000000000) (4070693/125000000) hM hi7 (by norm_num)
  have hYI := isub (-31249773747/10000000000) (-2535656069/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-13/64) (-9/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-440564820843/2000000000) (-54555176693/250000000) hm hsq (by norm_num)
  have hwi := imul_nn (73837673611/10000000000) (23179796007/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (372154665229/10000000000) (57398107793/1250000000) hw hr7 (by norm_num)
  have g2 := imul_px (-241556053/200000000) (-6770794063/10000000000) hwi hi7 (by norm_num)
  have hZ := iadd (360076862579/10000000000) (452414068281/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-9663786971/5000000000) (-6296156563/5000000000) hwi hr7 (by norm_num)
  have g4 := imul_nx (50026205923/2500000000) (3586808259/125000000) hw hi7 (by norm_num)
  have hZI := isub (-153136117331/5000000000) (-106348568409/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-44543006099/5000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (-48901019621/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (18782091253/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (29737477369/5000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (48901019621/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_neg (d := (48901019621/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (18782091253/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (3/4) (13/16) (8545/576) (974623/4194304) (48901019621/10000000000) (18782091253/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (85061/5760) ≤ t) (h4 : t ≤ (8545/576)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (85061/5760) ≤ t ∧ t ≤ (8545/576) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp54 rp55 h1 h2
  have hx2r : (3275544018085016103/320000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (592294265789232653/57600000000000000) := imul_nn (3275544018085016103/320000000000000000) (592294265789232653/57600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4144439/1048576) (4193993/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8143/2048) (24777/1048576) (by norm_num) hx2
  have hc2r : (-6890699171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6538664161/10000000000) := cos_encl2 _ (8143/2048) (isub (-6890699171/10000000000) (-6538664161/10000000000) (imul_py (-839452383/1250000000) (-1678436067/2500000000) pt66.1 hd2.1 (by norm_num)) (imul_nx (-175080107/10000000000) (175080107/10000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7568169133/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7248731371/10000000000) := sin_encl2 _ (8143/2048) (iadd (-7568169133/10000000000) (-7248731371/10000000000) (imul_py (-7409484503/10000000000) (-7407416001/10000000000) pt66.2 hd2.1 (by norm_num)) (imul_nx (-15868463/1000000000) (15868463/1000000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-6890699171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6538664161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7568169133/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7248731371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1961762999/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3565230787/10000000000) := imul_px (-1961762999/5000000000) (-3565230787/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-4309273647/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-3952397557/10000000000) := imul_px (-4309273647/10000000000) (-3952397557/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3038237001/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6434769213/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-4309273647/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-3952397557/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp56 rp57 h1 h2
  have hx3r : (46724529943159413929/2880000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1877528401335319291/115200000000000000) := imul_nn (46724529943159413929/2880000000000000000) (1877528401335319291/115200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (3834695/1048576) (3912889/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (3783/1024) (39097/1048576) (by norm_num) hx3
  have hc3r : (-8706633781/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2077299727/2500000000) := cos_encl2 _ (3783/1024) (isub (-8706633781/10000000000) (-2077299727/2500000000) (imul_py (-4255437183/5000000000) (-8504958323/10000000000) pt67.1 hd3.1 (by norm_num)) (imul_nx (-39151883/2000000000) (39151883/2000000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-5567574561/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232313859/2500000000) := sin_encl2 _ (3783/1024) (iadd (-5567574561/10000000000) (-1232313859/2500000000) (imul_py (-5250239761/10000000000) (-1311647559/2500000000) pt67.2 hd3.1 (by norm_num)) (imul_nx (-793337/25000000) (793337/25000000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8706633781/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2077299727/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-5567574561/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1232313859/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3566066111/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3177443903/10000000000) := imul_px (-3566066111/10000000000) (-3177443903/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2280369137/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1884950981/10000000000) := imul_px (-2280369137/10000000000) (-1884950981/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2510407891/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (325732531/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-205926337/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-2918674269/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2719671/8388608) := rpow_mid 4 (by norm_num) rp58 rp59 h1 h2
  have hx4r : (19653264108523281073/960000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (118458853157770651/5760000000000000) := imul_nn (19653264108523281073/960000000000000000) (118458853157770651/5760000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1701411/1048576) (1799645/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3419/2048) (49117/1048576) (by norm_num) hx4
  have hc4r : (-362728343/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2070217/40000000) := cos_encl2 _ (3419/2048) (isub (-362728343/2500000000) (-2070217/40000000) (imul_py (-492386997/5000000000) (-245923407/2500000000) pt68.1 hd4.1 (by norm_num)) (imul_px (-233069689/5000000000) (233069689/5000000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4947173551/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1249690161/1250000000) := sin_encl2 _ (3419/2048) (iadd (4947173551/5000000000) (1249690161/1250000000) (imul_nn (9940475513/10000000000) (9951392877/10000000000) pt68.2 hd4.1 (by norm_num)) (imul_nx (-46128411/10000000000) (46128411/10000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-362728343/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2070217/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4947173551/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1249690161/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-235200347/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-38467433/2500000000) := imul_px (-235200347/5000000000) (-38467433/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2941605719/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1620648427/5000000000) := imul_nn (2941605719/10000000000) (1620648427/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2040007197/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1551727789/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-729607413/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-649012921/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (4537399/16777216) := rpow_mid 5 (by norm_num) rp60 rp61 h1 h2
  have hx5r : (45633466089825872729/1920000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (275052939235139791/11520000000000000) := imul_nn (45633466089825872729/1920000000000000000) (275052939235139791/11520000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2578325/524288) (2635371/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (10183/2048) (28523/524288) (by norm_num) hx5
  have hc5r : (509772341/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (96701519/312500000) := cos_encl2 _ (10183/2048) (isub (509772341/2500000000) (96701519/312500000) (imul_nn (51297367/200000000) (1284334811/5000000000) pt69.1 hd5.1 (by norm_num)) (imul_nx (-262889493/5000000000) (262889493/5000000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4902105921/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9510421547/10000000000) := sin_encl2 _ (10183/2048) (iadd (-4902105921/5000000000) (-9510421547/10000000000) (imul_py (-2416116931/2500000000) (-1930033133/2000000000) pt69.2 hd5.1 (by norm_num)) (imul_px (-69872059/5000000000) (69872059/5000000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (509772341/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (96701519/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4902105921/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9510421547/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (498697567/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (836893799/10000000000) := imul_nn (498697567/10000000000) (836893799/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1325774819/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2325952053/10000000000) := imul_px (-1325774819/5000000000) (-2325952053/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (634676191/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3940349377/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-6299586703/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-4922003737/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1956331/8388608) := rpow_mid 6 (by norm_num) rp62 rp63 h1 h2
  have hx6r : (152408852211928139381/5760000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (612423386582453401/23040000000000000) := imul_nn (152408852211928139381/5760000000000000000) (612423386582453401/23040000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (173949/131072) (189827/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (1421/1024) (7939/131072) (by norm_num) hx6
  have hc6r : (1221883571/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (19330951/80000000) := cos_encl2 _ (1421/1024) (isub (1221883571/10000000000) (19330951/80000000) (imul_nn (363491247/2000000000) (1820796211/10000000000) pt70.1 hd6.1 (by norm_num)) (imul_px (-74446583/1250000000) (74446583/1250000000) pt70.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1940903171/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1242890387/1250000000) := sin_encl2 _ (1421/1024) (iadd (1940903171/2000000000) (1242890387/1250000000) (imul_nn (9814801051/10000000000) (98328379/100000000) pt70.2 hd6.1 (by norm_num)) (imul_px (-27571299/2500000000) (27571299/2500000000) pt70.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1221883571/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (19330951/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1940903171/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1242890387/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (254769313/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (563528221/10000000000) := imul_nn (254769313/10000000000) (563528221/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (2023443883/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2318863863/10000000000) := imul_nn (2023443883/10000000000) (2318863863/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2793474077/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2251938799/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-213807141/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1301569937/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1726029/8388608) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7r : (165521063188714532119/5760000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (277130037061421053/9600000000000000) := imul_nn (165521063188714532119/5760000000000000000) (277130037061421053/9600000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3778597/1048576) (3916763/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (7515/2048) (69083/1048576) (by norm_num) hx7
  have hc7r : (-897079621/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8288385661/10000000000) := cos_encl2 _ (7515/2048) (isub (-897079621/1000000000) (-8288385661/10000000000) (imul_py (-4319482677/5000000000) (-8620216517/10000000000) pt71.1 hd7.1 (by norm_num)) (imul_nx (-41478857/1250000000) (41478857/1250000000) pt71.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-2802925669/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4456603953/10000000000) := sin_encl2 _ (7515/2048) (iadd (-2802925669/5000000000) (-4456603953/10000000000) (imul_py (-5036693123/10000000000) (-628220271/1250000000) pt71.2 hd7.1 (by norm_num)) (imul_nx (-113831643/2000000000) (113831643/2000000000) pt71.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-897079621/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-8288385661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-2802925669/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4456603953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-461454821/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-188763861/1250000000) := imul_px (-461454821/2500000000) (-188763861/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (-1153452633/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-811975507/10000000000) := imul_px (-1153452633/10000000000) (-811975507/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (947654793/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (299376671/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5429595453/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-3415115381/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-561331259/10000000000) (-118456849/10000000000) hM hS7 (by norm_num)
  have e2 := imul_px (-80548425601/10000000000) (-50432834969/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-3230183747/2500000000) (-1321347027/1250000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (-11753811481/1250000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (-30561034017/5000000000) := iadd (-11753811481/1250000000) (-30561034017/5000000000) (iadd (-4055487843/500000000) (-25275645909/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (699726253/500000000) (11103184261/2500000000) hT hS7 (by norm_num)
  have f2 := imul_nx (213444711/5000000000) (254512287/2500000000) hM hI7 (by norm_num)
  have f3 := icmul (-8074168431/10000000000) (-5683828549/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (18660304461/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (52060016053/10000000000) := isub (18660304461/10000000000) (52060016053/10000000000) (isub (1622059489/1250000000) (21992923811/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (13/16) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (5/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (188763861/10000000000) (86522779/2500000000) hM hr7 (by norm_num)
  have u2 := imul_px (-2138943739/1250000000) (-11990876493/10000000000) hT hi7 (by norm_num)
  have hY := iadd (-16922786051/10000000000) (-11644785377/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-27382857261/10000000000) (-5575153743/2500000000) hT hr7 (by norm_num)
  have v2 := imul_nx (50748469/5000000000) (216272369/10000000000) hM hi7 (by norm_num)
  have hYI := isub (-2759912963/1000000000) (-2240211191/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-21/128) (-13/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-440486695843/2000000000) (-13636352767/62500000) hm hsq (by norm_num)
  have hwi := imul_nn (92297092013/10000000000) (55631510417/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (10296202393/312500000) (406529418767/10000000000) hw hr7 (by norm_num)
  have g2 := imul_px (-6416831217/5000000000) (-468393613/625000000) hwi hi7 (by norm_num)
  have hZ := iadd (158322407071/5000000000) (399035120959/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-10268571473/5000000000) (-13937884357/10000000000) hwi hr7 (by norm_num)
  have g4 := imul_nx (7086326049/400000000) (254040269561/10000000000) hw hi7 (by norm_num)
  have hZI := isub (-274577412507/10000000000) (-95548017791/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-2110962951/250000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (-47910256901/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5318516339/2000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (1987019627/312500000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (47910256901/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_neg (d := (47910256901/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (5318516339/2000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (13/16) (7/8) (8545/576) (1726029/8388608) (47910256901/10000000000) (5318516339/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (147/10) ≤ t) (h4 : t ≤ (85061/5760)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/10) ≤ t ∧ t ≤ (85061/5760) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp72 rp73 h1 h2
  have hx2r : (50946317771087529/5000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (29479896162842550437/2880000000000000000) := imul_nn (50946317771087529/5000000000000000) (29479896162842550437/2880000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4095819/1048576) (4145333/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (503/128) (24757/1048576) (by norm_num) hx2
  have hc2r : (-7219372021/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1720652463/2500000000) := cos_encl2 _ (503/128) (isub (-7219372021/10000000000) (-1720652463/2500000000) (imul_py (-110187089/156250000) (-7050008177/10000000000) pt33.1 hd2.1 (by norm_num)) (imul_nx (-6695933/400000000) (6695933/400000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-3628304209/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-216301139/312500000) := sin_encl2 _ (503/128) (iadd (-3628304209/5000000000) (-216301139/312500000) (imul_py (-7090110507/10000000000) (-7088134359/10000000000) pt33.2 hd2.1 (by norm_num)) (imul_nx (-166497911/10000000000) (166497911/10000000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7219372021/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1720652463/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-3628304209/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-216301139/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-787278283/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-688260821/2000000000) := imul_px (-787278283/2000000000) (-688260821/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-3956694709/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1730408699/5000000000) := imul_px (-3956694709/10000000000) (-1730408699/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1212721717/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1311739179/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-3956694709/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1730408699/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp74 rp75 h1 h2
  have hx3r : (80748003217037583/5000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (93449059886473723939/5760000000000000000) := imul_nn (80748003217037583/5000000000000000) (93449059886473723939/5760000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (3756845/1048576) (3835091/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (3707/1024) (39123/1048576) (by norm_num) hx3
  have hc3r : (-4524278533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1739754057/2000000000) := cos_encl2 _ (3707/1024) (isub (-4524278533/5000000000) (-1739754057/2000000000) (imul_py (-4438376483/5000000000) (-1774114877/2000000000) pt36.1 hd3.1 (by norm_num)) (imul_nx (-1718041/100000000) (1718041/100000000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-4935896407/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-533787173/1250000000) := sin_encl2 _ (3707/1024) (iadd (-4935896407/10000000000) (-533787173/1250000000) (imul_py (-184187977/400000000) (-2300747183/5000000000) pt36.2 hd3.1 (by norm_num)) (imul_nx (-165598491/5000000000) (165598491/5000000000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4524278533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1739754057/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-4935896407/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-533787173/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-865044429/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-579917777/2000000000) := imul_px (-865044429/2500000000) (-579917777/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (-377498393/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1423431867/10000000000) := imul_px (-377498393/2000000000) (-1423431867/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2603430869/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (365910701/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-2922093337/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-976849853/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp76 rp77 h1 h2
  have hx4r : (101892635542243413/5000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (5895979232564733379/288000000000000000) := imul_nn (101892635542243413/5000000000000000) (5895979232564733379/288000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (801515/524288) (850709/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (3227/2048) (24597/524288) (by norm_num) hx4
  have hc4r : (-64752177/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (105081563/2500000000) := cos_encl2 _ (3227/2048) (isub (-64752177/1250000000) (105081563/2500000000) (imul_py (-1954899/400000000) (-48818689/10000000000) pt39.1 hd4.1 (by norm_num)) (imul_px (-469144941/10000000000) (469144941/10000000000) pt39.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9986582737/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10002173429/10000000000) := sin_encl2 _ (3227/2048) (iadd (9986582737/10000000000) (10002173429/10000000000) (imul_nn (1248609449/1250000000) (4999940287/5000000000) pt39.2 hd4.1 (by norm_num)) (imul_nx (-458571/2000000000) (458571/2000000000) pt39.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-64752177/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (105081563/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9986582737/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10002173429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-154007587/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (62481907/5000000000) := imul_px (-154007587/10000000000) (62481907/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2496644493/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1486832823/5000000000) := imul_nn (2496644493/10000000000) (1486832823/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1224711641/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (473008853/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3347542181/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1910583619/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp78 rp79 h1 h2
  have hx5r : (236587373127675549/10000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (13690039826963268439/576000000000000000) := imul_nn (236587373127675549/10000000000000000) (13690039826963268439/576000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2521395/524288) (2578637/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (9961/2048) (28621/524288) (by norm_num) hx5
  have hc5r : (483062063/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (409537921/2000000000) := cos_encl2 _ (9961/2048) (isub (483062063/5000000000) (409537921/2000000000) (imul_nn (1505783347/10000000000) (94251899/625000000) pt42.1 hd5.1 (by norm_num)) (imul_nx (-539659221/10000000000) (539659221/10000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9967962007/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2447146127/2500000000) := sin_encl2 _ (9961/2048) (iadd (-9967962007/10000000000) (-2447146127/2500000000) (imul_py (-617852393/625000000) (-9870908227/10000000000) pt42.2 hd5.1 (by norm_num)) (imul_px (-82323719/10000000000) (82323719/10000000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (483062063/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (409537921/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9967962007/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2447146127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (96612349/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (500801529/10000000000) := imul_nn (96612349/5000000000) (500801529/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-243785513/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-978857809/5000000000) := imul_px (-243785513/1000000000) (-978857809/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (132132399/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4284872353/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-5785397311/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3868299237/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp80 rp81 h1 h2
  have hx6r : (263388641976386787/10000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (30481770442416658129/1152000000000000000) := imul_nn (263388641976386787/10000000000000000) (30481770442416658129/1152000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (632327/524288) (695801/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1297/1024) (31737/524288) (by norm_num) hx6
  have hc6r : (2412218947/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3572793421/10000000000) := cos_encl2 _ (1297/1024) (isub (2412218947/10000000000) (3572793421/10000000000) (imul_nn (11678759/39062500) (187203129/625000000) pt45.1 hd6.1 (by norm_num)) (imul_px (-577543357/10000000000) (577543357/10000000000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9342091091/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4861098771/5000000000) := sin_encl2 _ (1297/1024) (iadd (9342091091/10000000000) (4861098771/5000000000) (imul_nn (2380851033/2500000000) (9540884501/10000000000) pt45.2 hd6.1 (by norm_num)) (imul_px (-181313041/10000000000) (181313041/10000000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2412218947/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3572793421/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9342091091/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4861098771/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (402036107/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (372473879/5000000000) := imul_nn (402036107/10000000000) (372473879/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (24328339/156250000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (506783377/2500000000) := imul_nn (24328339/156250000) (506783377/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (3044684087/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5029820111/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-845676723/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1841165729/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3056747/16777216) := rpow_mid 7 (by norm_num) rp82 rp83 h1 h2
  have hx7r : (286048791910993713/10000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13793421932405814037/480000000000000000) := imul_nn (286048791910993713/10000000000000000) (13793421932405814037/480000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (3640797/1048576) (3779107/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3623/1024) (69155/1048576) (by norm_num) hx7
  have hc7r : (-592431499/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178989069/200000000) := cos_encl2 _ (3623/1024) (isub (-592431499/625000000) (-178989069/200000000) (imul_py (-9224209077/10000000000) (-9204148357/10000000000) pt48.1 hd7.1 (by norm_num)) (imul_nx (-254694907/10000000000) (254694907/10000000000) pt48.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-4470209569/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3245112797/10000000000) := sin_encl2 _ (3623/1024) (iadd (-4470209569/10000000000) (-3245112797/10000000000) (imul_py (-482732569/1250000000) (-1926730907/5000000000) pt48.2 hd7.1 (by norm_num)) (imul_nx (-608349017/10000000000) (608349017/10000000000) pt48.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-592431499/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-178989069/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-4470209569/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3245112797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-215877677/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-639246103/5000000000) := imul_px (-215877677/1250000000) (-639246103/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-81445573/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-463587127/10000000000) := imul_px (-81445573/1000000000) (-463587127/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1317662671/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (750265581/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1008567869/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-288094107/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-468915989/10000000000) (0) hM hS7 (by norm_num)
  have e2 := imul_px (-37235152563/5000000000) (-33879866983/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-1511143739/1250000000) (-4474722721/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (-87028371027/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (-1713172497/400000000) := iadd (-87028371027/10000000000) (-1713172497/400000000) (iadd (-14987844223/2000000000) (-33879866983/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19369641263/10000000000) (13849466273/2500000000) hT hS7 (by norm_num)
  have f2 := imul_nx (0) (630354919/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (-570119011/1000000000) (-3245109889/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (21984396233/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (30549527601/5000000000) := isub (21984396233/10000000000) (30549527601/5000000000) (isub (2342410793/1250000000) (13849466273/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (215877677/10000000000) hM hr7 (by norm_num)
  have u2 := imul_px (-12027503273/10000000000) (-3407365383/5000000000) hT hi7 (by norm_num)
  have hY := iadd (-12027503273/10000000000) (-6598853089/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-25503848727/10000000000) (-4698458857/2500000000) hT hr7 (by norm_num)
  have v2 := imul_nx (0) (101806967/10000000000) hM hi7 (by norm_num)
  have hYI := isub (-12802827847/5000000000) (-4698458857/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2182050817721/10000000000) (-21609/100) hm hsq (by norm_num)
  have hwi := imul_nn (441/40) (147675347223/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (138134690397/5000000000) (376844849301/10000000000) hw hr7 (by norm_num)
  have g2 := imul_px (-12027503273/10000000000) (-204441923/400000000) hwi hi7 (by norm_num)
  have hZ := iadd (264241877521/10000000000) (185866900613/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-25503848727/10000000000) (-14095376571/10000000000) hwi hr7 (by norm_num)
  have g4 := imul_nx (100176542273/10000000000) (35543675833/2000000000) hw hi7 (by norm_num)
  have hZI := isub (-50805556973/2500000000) (-28567979711/2500000000) g3 g4 (by norm_num)
  have hPR2 : (-40291603923/5000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (-4048769799/1250000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2896200171/1000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (72541503063/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4048769799/1250000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_neg (d := (4048769799/1250000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (2896200171/1000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (7/8) (1) (85061/5760) (3056747/16777216) (4048769799/1250000000) (2896200171/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (85061/5760) ≤ t) (h4 : t ≤ (8545/576)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (85061/5760) ≤ t ∧ t ≤ (8545/576) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp72 rp73 h1 h2
  have hx2r : (3275544018085016103/320000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (592294265789232653/57600000000000000) := imul_nn (3275544018085016103/320000000000000000) (592294265789232653/57600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4144439/1048576) (4193993/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8143/2048) (24777/1048576) (by norm_num) hx2
  have hc2r : (-6890699171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6538664161/10000000000) := cos_encl2 _ (8143/2048) (isub (-6890699171/10000000000) (-6538664161/10000000000) (imul_py (-839452383/1250000000) (-1678436067/2500000000) pt66.1 hd2.1 (by norm_num)) (imul_nx (-175080107/10000000000) (175080107/10000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7568169133/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7248731371/10000000000) := sin_encl2 _ (8143/2048) (iadd (-7568169133/10000000000) (-7248731371/10000000000) (imul_py (-7409484503/10000000000) (-7407416001/10000000000) pt66.2 hd2.1 (by norm_num)) (imul_nx (-15868463/1000000000) (15868463/1000000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-6890699171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6538664161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7568169133/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7248731371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-234823827/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3269331301/10000000000) := imul_px (-234823827/625000000) (-3269331301/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-4126574433/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-3624364821/10000000000) := imul_px (-4126574433/10000000000) (-3624364821/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (390176173/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6730668699/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-4126574433/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-3624364821/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp74 rp75 h1 h2
  have hx3r : (46724529943159413929/2880000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1877528401335319291/115200000000000000) := imul_nn (46724529943159413929/2880000000000000000) (1877528401335319291/115200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (3834695/1048576) (3912889/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (3783/1024) (39097/1048576) (by norm_num) hx3
  have hc3r : (-8706633781/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2077299727/2500000000) := cos_encl2 _ (3783/1024) (isub (-8706633781/10000000000) (-2077299727/2500000000) (imul_py (-4255437183/5000000000) (-8504958323/10000000000) pt67.1 hd3.1 (by norm_num)) (imul_nx (-39151883/2000000000) (39151883/2000000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-5567574561/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232313859/2500000000) := sin_encl2 _ (3783/1024) (iadd (-5567574561/10000000000) (-1232313859/2500000000) (imul_py (-5250239761/10000000000) (-1311647559/2500000000) pt67.2 hd3.1 (by norm_num)) (imul_nx (-793337/25000000) (793337/25000000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8706633781/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2077299727/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-5567574561/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1232313859/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3329425893/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2769731813/10000000000) := imul_px (-3329425893/10000000000) (-2769731813/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1064523177/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1643084459/10000000000) := imul_px (-1064523177/5000000000) (-1643084459/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (23307143/80000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1980468443/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-6255620787/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-16460779/31250000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp76 rp77 h1 h2
  have hx4r : (19653264108523281073/960000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (118458853157770651/5760000000000000) := imul_nn (19653264108523281073/960000000000000000) (118458853157770651/5760000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1701411/1048576) (1799645/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3419/2048) (49117/1048576) (by norm_num) hx4
  have hc4r : (-362728343/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2070217/40000000) := cos_encl2 _ (3419/2048) (isub (-362728343/2500000000) (-2070217/40000000) (imul_py (-492386997/5000000000) (-245923407/2500000000) pt68.1 hd4.1 (by norm_num)) (imul_px (-233069689/5000000000) (233069689/5000000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4947173551/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1249690161/1250000000) := sin_encl2 _ (3419/2048) (iadd (4947173551/5000000000) (1249690161/1250000000) (imul_nn (9940475513/10000000000) (9951392877/10000000000) pt68.2 hd4.1 (by norm_num)) (imul_nx (-46128411/10000000000) (46128411/10000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-362728343/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2070217/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4947173551/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1249690161/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-107839843/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-258777/20000000) := imul_px (-107839843/2500000000) (-258777/20000000) hp4 hc4 (by norm_num)
  have hi4 : (618396399/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (594456511/2000000000) := imul_nn (618396399/2500000000) (594456511/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2482033503/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1915774193/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3782035191/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-91806669/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp78 rp79 h1 h2
  have hx5r : (45633466089825872729/1920000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (275052939235139791/11520000000000000) := imul_nn (45633466089825872729/1920000000000000000) (275052939235139791/11520000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2578325/524288) (2635371/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (10183/2048) (28523/524288) (by norm_num) hx5
  have hc5r : (509772341/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (96701519/312500000) := cos_encl2 _ (10183/2048) (isub (509772341/2500000000) (96701519/312500000) (imul_nn (51297367/200000000) (1284334811/5000000000) pt69.1 hd5.1 (by norm_num)) (imul_nx (-262889493/5000000000) (262889493/5000000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4902105921/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9510421547/10000000000) := sin_encl2 _ (10183/2048) (iadd (-4902105921/5000000000) (-9510421547/10000000000) (imul_py (-2416116931/2500000000) (-1930033133/2000000000) pt69.2 hd5.1 (by norm_num)) (imul_px (-69872059/5000000000) (69872059/5000000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (509772341/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (96701519/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4902105921/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9510421547/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (81563521/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (378403199/5000000000) := imul_nn (81563521/2000000000) (378403199/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1198903453/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-951041531/5000000000) := imul_px (-1198903453/5000000000) (-951041531/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (722462777/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (143386087/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-6179842097/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-4197249787/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp80 rp81 h1 h2
  have hx6r : (152408852211928139381/5760000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (612423386582453401/23040000000000000) := imul_nn (152408852211928139381/5760000000000000000) (612423386582453401/23040000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (173949/131072) (189827/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (1421/1024) (7939/131072) (by norm_num) hx6
  have hc6r : (1221883571/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (19330951/80000000) := cos_encl2 _ (1421/1024) (isub (1221883571/10000000000) (19330951/80000000) (imul_nn (363491247/2000000000) (1820796211/10000000000) pt70.1 hd6.1 (by norm_num)) (imul_px (-74446583/1250000000) (74446583/1250000000) pt70.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1940903171/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1242890387/1250000000) := sin_encl2 _ (1421/1024) (iadd (1940903171/2000000000) (1242890387/1250000000) (imul_nn (9814801051/10000000000) (98328379/100000000) pt70.2 hd6.1 (by norm_num)) (imul_px (-27571299/2500000000) (27571299/2500000000) pt70.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1221883571/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (19330951/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1940903171/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1242890387/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (203647067/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (25191333/500000000) := imul_nn (203647067/10000000000) (25191333/500000000) hp6 hc6 (by norm_num)
  have hi6 : (808708883/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2073197743/10000000000) := imul_nn (808708883/5000000000) (2073197743/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (123739927/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1273045361/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4562424331/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-531013011/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-636522681/10000000000) (0) hM hS6 (by norm_num)
  have e2 := imul_px (-33841940893/5000000000) (-31367012311/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (610941201/5000000000) (75573999/250000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (-13419704413/2000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (-28344052351/10000000000) := iadd (-13419704413/2000000000) (-28344052351/10000000000) (iadd (-68320404467/10000000000) (-31367012311/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2855208857/625000000) (37771432673/5000000000) hT hS6 (by norm_num)
  have f2 := imul_nx (0) (285151521/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (2426126649/2500000000) (6219593229/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (8168463053/2500000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (52670687/8000000) := isub (8168463053/2500000000) (52670687/8000000) (isub (4511303867/1000000000) (37771432673/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-62978333/10000000000) (0) hM hr6 (by norm_num)
  have u2 := imul_nn (23885273019/10000000000) (3075603249/1000000000) hT hi6 (by norm_num)
  have hY := iadd (11911147343/5000000000) (3075603249/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3007365133/10000000000) (747430349/1000000000) hT hr6 (by norm_num)
  have v2 := imul_py (-129574859/5000000000) (0) hM hi6 (by norm_num)
  have hYI := isub (3007365133/10000000000) (966681651/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-440408570843/2000000000) (-54520020443/250000000) hm hsq (by norm_num)
  have hwi := imul_nn (6922281901/625000000) (29670138889/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-55472394821/5000000000) (-44411369023/10000000000) hw hr6 (by norm_num)
  have g2 := imul_nn (4478488691/2500000000) (3075603249/1000000000) hwi hi6 (by norm_num)
  have hZ := iadd (-46515417439/5000000000) (-13655336533/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2255523849/10000000000) (747430349/1000000000) hwi hr6 (by norm_num)
  have g4 := imul_py (-91305405507/2000000000) (-88181649667/2500000000) hw hi6 (by norm_num)
  have hZI := isub (354982122517/10000000000) (18560053241/400000000) g3 g4 (by norm_num)
  have hPR2 : (-83768633239/10000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (-8088971429/2000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6747486573/2000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (14155827823/2000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8088971429/2000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_neg (d := (8088971429/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (6747486573/2000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (7/8) (1) (8545/576) (3498145/16777216) (8088971429/2000000000) (6747486573/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

end RB2_H1_c3
end EM

#print axioms EM.RB2_H1_c3.tile0
#print axioms EM.RB2_H1_c3.tile1
#print axioms EM.RB2_H1_c3.tile2
#print axioms EM.RB2_H1_c3.tile3
#print axioms EM.RB2_H1_c3.tile4
#print axioms EM.RB2_H1_c3.tile5
#print axioms EM.RB2_H1_c3.tile6
#print axioms EM.RB2_H1_c3.tile7
