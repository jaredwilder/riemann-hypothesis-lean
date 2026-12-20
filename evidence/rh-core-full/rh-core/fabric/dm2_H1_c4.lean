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
namespace RB2_H1_c4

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

theorem pt0 : ((-795131251/1250000000) ≤ Real.cos (8239/2048) ∧ Real.cos (8239/2048) ≤ (-6361050007/10000000000)) ∧ ((-1543205013/2000000000) ≤ Real.sin (8239/2048) ∧ Real.sin (8239/2048) ≤ (-964503133/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 7 8 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 6 8 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-8098135787/10000000000) ≤ Real.cos (3859/1024) ∧ Real.cos (3859/1024) ≤ (-4049067893/5000000000)) ∧ ((-5866872829/10000000000) ≤ Real.sin (3859/1024) ∧ Real.sin (3859/1024) ≤ (-1466718207/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 7 8 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 6 8 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-1912026609/10000000000) ≤ Real.cos (3611/2048) ∧ Real.cos (3611/2048) ≤ (-119501663/625000000)) ∧ ((9815505807/10000000000) ≤ Real.sin (3611/2048) ∧ Real.sin (3611/2048) ≤ (613469113/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 7 8 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 6 8 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((1801855563/5000000000) ≤ Real.cos (5203/1024) ∧ Real.cos (5203/1024) ≤ (3603711127/10000000000)) ∧ ((-1865618033/2000000000) ≤ Real.sin (5203/1024) ∧ Real.sin (5203/1024) ≤ (-2332022541/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 7 8 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 6 8 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((309837683/5000000000) ≤ Real.cos (1545/1024) ∧ Real.cos (1545/1024) ≤ (619675367/10000000000)) ∧ ((4990390827/5000000000) ≤ Real.sin (1545/1024) ∧ Real.sin (1545/1024) ≤ (1996156331/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 7 8 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 6 8 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-7904894567/10000000000) ≤ Real.cos (973/256) ∧ Real.cos (973/256) ≤ (-3952447283/5000000000)) ∧ ((-6124756477/10000000000) ≤ Real.sin (973/256) ∧ Real.sin (973/256) ≤ (-1531189119/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 7 8 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 6 8 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((878991857/1000000000) ≤ Real.cos (5925/1024) ∧ Real.cos (5925/1024) ≤ (8789918571/10000000000)) ∧ ((-2384183903/5000000000) ≤ Real.sin (5925/1024) ∧ Real.sin (5925/1024) ≤ (-953673561/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (7/8) 7 8 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 6 8 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((622297977/2000000000) ≤ Real.cos (2569/2048) ∧ Real.cos (2569/2048) ≤ (1555744943/5000000000)) ∧ ((1900722291/2000000000) ≤ Real.sin (2569/2048) ∧ Real.sin (2569/2048) ≤ (148493929/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (7/8) 7 8 (2453337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 9 (by norm_num) (3/4) 6 8 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-2996253297/5000000000) ≤ Real.cos (8335/2048) ∧ Real.cos (8335/2048) ≤ (-5992506593/10000000000)) ∧ ((-500350911/625000000) ≤ Real.sin (8335/2048) ∧ Real.sin (8335/2048) ≤ (-320224583/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt25 : ((-1910202431/2500000000) ≤ Real.cos (3935/1024) ∧ Real.cos (3935/1024) ≤ (-7640809723/10000000000)) ∧ ((-6451203513/10000000000) ≤ Real.sin (3935/1024) ∧ Real.sin (3935/1024) ≤ (-806400439/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt26 : ((-704450497/2500000000) ≤ Real.cos (1901/1024) ∧ Real.cos (1901/1024) ≤ (-2817801987/10000000000)) ∧ ((4797394917/5000000000) ≤ Real.sin (1901/1024) ∧ Real.sin (1901/1024) ≤ (1918957967/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt27 : ((4591731003/10000000000) ≤ Real.cos (2657/512) ∧ Real.cos (2657/512) ≤ (1147932751/2500000000)) ∧ ((-8883468151/10000000000) ≤ Real.sin (2657/512) ∧ Real.sin (2657/512) ≤ (-177669363/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((-73815139/1250000000) ≤ Real.cos (1669/1024) ∧ Real.cos (1669/1024) ≤ (-590521111/10000000000)) ∧ ((4991274507/5000000000) ≤ Real.sin (1669/1024) ∧ Real.sin (1669/1024) ≤ (1996509803/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt29 : ((-7034642857/10000000000) ≤ Real.cos (8053/2048) ∧ Real.cos (8053/2048) ≤ (-879330357/1250000000)) ∧ ((-1776826523/2500000000) ≤ Real.sin (8053/2048) ∧ Real.sin (8053/2048) ≤ (-7107306091/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((4685746751/5000000000) ≤ Real.cos (6069/1024) ∧ Real.cos (6069/1024) ≤ (9371493503/10000000000)) ∧ ((-3489284961/10000000000) ≤ Real.sin (6069/1024) ∧ Real.sin (6069/1024) ≤ (-21808031/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((-772309399/1250000000) ≤ Real.cos (8287/2048) ∧ Real.cos (8287/2048) ≤ (-6178475191/10000000000)) ∧ ((-7862979353/10000000000) ≤ Real.sin (8287/2048) ∧ Real.sin (8287/2048) ≤ (-982872419/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp32 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 8 8 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 7 8 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt34 : ((-3937447207/5000000000) ≤ Real.cos (3897/1024) ∧ Real.cos (3897/1024) ≤ (-7874894413/10000000000)) ∧ ((-6163281429/10000000000) ≤ Real.sin (3897/1024) ∧ Real.sin (3897/1024) ≤ (-1540820357/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp35 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 8 8 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((3:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (6415625/16777216) :=
  rpow_hi 3 (by norm_num) (7/8) 7 8 (6415625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt37 : ((-2369859737/10000000000) ≤ Real.cos (3707/2048) ∧ Real.cos (3707/2048) ≤ (-296232467/1250000000)) ∧ ((1943026143/2000000000) ≤ Real.sin (3707/2048) ∧ Real.sin (3707/2048) ≤ (2428782679/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp38 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 8 8 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (((4:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (4987899/16777216) :=
  rpow_hi 4 (by norm_num) (7/8) 7 8 (4987899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt40 : ((4103747081/10000000000) ≤ Real.cos (10517/2048) ∧ Real.cos (10517/2048) ≤ (2051873541/5000000000)) ∧ ((-9119169913/10000000000) ≤ Real.sin (10517/2048) ∧ Real.sin (10517/2048) ≤ (-1139896239/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp41 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 8 8 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((5:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1025797/4194304) :=
  rpow_hi 5 (by norm_num) (7/8) 7 8 (1025797/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt43 : ((14603887/10000000000) ≤ Real.cos (1607/1024) ∧ Real.cos (1607/1024) ≤ (912743/625000000)) ∧ ((1249998667/1250000000) ≤ Real.sin (1607/1024) ∧ Real.sin (1607/1024) ≤ (9999989337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp44 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 8 8 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((6:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3498145/16777216) :=
  rpow_hi 6 (by norm_num) (7/8) 7 8 (3498145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt46 : ((-2805399231/5000000000) ≤ Real.cos (8431/2048) ∧ Real.cos (8431/2048) ≤ (-5610798461/10000000000)) ∧ ((-1655523369/2000000000) ≤ Real.sin (8431/2048) ∧ Real.sin (8431/2048) ≤ (-2069404211/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp47 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 9 16 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 8 16 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt49 : ((-892676771/1250000000) ≤ Real.cos (4011/1024) ∧ Real.cos (4011/1024) ≤ (-7141414167/10000000000)) ∧ ((-140000291/200000000) ≤ Real.sin (4011/1024) ∧ Real.sin (4011/1024) ≤ (-7000014549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp50 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 9 16 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 8 16 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt52 : ((-1851811309/5000000000) ≤ Real.cos (1997/1024) ∧ Real.cos (1997/1024) ≤ (-3703622617/10000000000)) ∧ ((9288873963/10000000000) ≤ Real.sin (1997/1024) ∧ Real.sin (1997/1024) ≤ (2322218491/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp53 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 9 16 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 8 16 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt55 : ((1382479697/2500000000) ≤ Real.cos (10851/2048) ∧ Real.cos (10851/2048) ≤ (5529918789/10000000000)) ∧ ((-833186643/1000000000) ≤ Real.sin (10851/2048) ∧ Real.sin (10851/2048) ≤ (-8331866429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp56 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 9 16 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 8 16 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt58 : ((-1787264963/10000000000) ≤ Real.cos (3585/2048) ∧ Real.cos (3585/2048) ≤ (-893632481/5000000000)) ∧ ((9838987953/10000000000) ≤ Real.sin (3585/2048) ∧ Real.sin (3585/2048) ≤ (4919493977/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp59 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 9 16 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 8 16 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt61 : ((-1208640483/2000000000) ≤ Real.cos (4161/1024) ∧ Real.cos (4161/1024) ≤ (-3021601207/5000000000)) ∧ ((-995926897/1250000000) ≤ Real.sin (4161/1024) ∧ Real.sin (4161/1024) ≤ (-318696607/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp62 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 9 16 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 8 16 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt64 : ((4883500983/5000000000) ≤ Real.cos (12425/2048) ∧ Real.cos (12425/2048) ≤ (9767001967/10000000000)) ∧ ((-2146083079/10000000000) ≤ Real.sin (12425/2048) ∧ Real.sin (12425/2048) ≤ (-1073041539/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp65 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 9 16 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 8 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt67 : ((97627773/5000000000) ≤ Real.cos (3177/2048) ∧ Real.cos (3177/2048) ≤ (195255547/10000000000)) ∧ ((9998093581/10000000000) ≤ Real.sin (3177/2048) ∧ Real.sin (3177/2048) ≤ (4999046791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp68 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 9 16 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 8 16 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt70 : ((-9999524037/10000000000) ≤ Real.cos (3207/1024) ∧ Real.cos (3207/1024) ≤ (-2499881009/2500000000)) ∧ ((24391403/2500000000) ≤ Real.sin (3207/1024) ∧ Real.sin (3207/1024) ≤ (97565613/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp71 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 9 16 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 8 16 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 10 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 9 16 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 10 16 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 9 16 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((-5216764173/10000000000) ≤ Real.cos (8527/2048) ∧ Real.cos (8527/2048) ≤ (-1304191043/2500000000)) ∧ ((-8531434321/10000000000) ≤ Real.sin (8527/2048) ∧ Real.sin (8527/2048) ≤ (-106642929/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((-6602698737/10000000000) ≤ Real.cos (4087/1024) ∧ Real.cos (4087/1024) ≤ (-412668671/625000000)) ∧ ((-7510284243/10000000000) ≤ Real.sin (4087/1024) ∧ Real.sin (4087/1024) ≤ (-3755142121/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((-4450113/9765625) ≤ Real.cos (2093/1024) ∧ Real.cos (2093/1024) ≤ (-4556915711/10000000000)) ∧ ((278168043/312500000) ≤ Real.sin (2093/1024) ∧ Real.sin (2093/1024) ≤ (8901377377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((3201303427/5000000000) ≤ Real.cos (5537/1024) ∧ Real.cos (5537/1024) ≤ (1280521371/2000000000)) ∧ ((-3840788509/5000000000) ≤ Real.sin (5537/1024) ∧ Real.sin (5537/1024) ≤ (-7681577017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-740676819/2500000000) ≤ Real.cos (3833/2048) ∧ Real.cos (3833/2048) ≤ (-118508291/400000000)) ∧ ((9551040027/10000000000) ≤ Real.sin (3833/2048) ∧ Real.sin (3833/2048) ≤ (2387760007/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((-4947653201/10000000000) ≤ Real.cos (8591/2048) ∧ Real.cos (8591/2048) ≤ (-12369133/25000000)) ∧ ((-8690266269/10000000000) ≤ Real.sin (8591/2048) ∧ Real.sin (8591/2048) ≤ (-2172566567/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((9971387107/10000000000) ≤ Real.cos (12713/2048) ∧ Real.cos (12713/2048) ≤ (2492846777/2500000000)) ∧ ((-15118719/200000000) ≤ Real.sin (12713/2048) ∧ Real.sin (12713/2048) ≤ (-755935949/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-128069717/1000000000) ≤ Real.cos (435/256) ∧ Real.cos (435/256) ≤ (-1280697169/10000000000)) ∧ ((396706067/400000000) ≤ Real.sin (435/256) ∧ Real.sin (435/256) ≤ (2479412919/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 6 8 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 5 8 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 6 8 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 5 8 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 6 8 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 5 8 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 6 8 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 5 8 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 6 8 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 5 8 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 6 8 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 5 8 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 6 8 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 5 8 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 6 8 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 5 8 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 6 8 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 5 8 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (8545/576) ≤ t) (h4 : t ≤ (28613/1920)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (8545/576) ≤ t ∧ t ≤ (28613/1920) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (65810473976408607/6400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9916510138693571621/960000000000000000) := imul_nn (65810473976408607/6400000000000000) (9916510138693571621/960000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2096829/524288) (2121539/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (8239/2048) (12355/524288) (by norm_num) hx2
  have hc2r : (-1308576079/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6177453401/10000000000) := cos_encl2 _ (8239/2048) (isub (-1308576079/2000000000) (-6177453401/10000000000) (imul_py (-795131251/1250000000) (-1589820947/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-181830387/10000000000) (181830387/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7865925069/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-945497827/1250000000) := sin_encl2 _ (8239/2048) (iadd (-7865925069/10000000000) (-945497827/1250000000) (imul_py (-1543205013/2000000000) (-385694131/500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-37475001/2500000000) (37475001/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1308576079/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6177453401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7865925069/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-945497827/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-778084201/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1684139643/5000000000) := imul_px (-778084201/2000000000) (-1684139643/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-4677108287/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4124289463/10000000000) := imul_px (-4677108287/10000000000) (-4124289463/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1221915799/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3315860357/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-4677108287/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4124289463/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (938764200666103601/57600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31434593415686068387/1920000000000000000) := imul_nn (938764200666103601/57600000000000000) (31434593415686068387/1920000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (122267/32768) (124709/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (3859/1024) (1221/32768) (by norm_num) hx3
  have hc3r : (-1663349397/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7873902643/10000000000) := cos_encl2 _ (3859/1024) (isub (-1663349397/2000000000) (-7873902643/10000000000) (imul_py (-8098135787/10000000000) (-8092513841/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-109305599/5000000000) (109305599/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1233725053/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-111220949/200000000) := sin_encl2 _ (3859/1024) (iadd (-1233725053/2000000000) (-111220949/200000000) (imul_py (-5866872829/10000000000) (-2931399943/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-75438109/2500000000) (75438109/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1663349397/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7873902643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1233725053/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-111220949/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-456060773/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-752746571/2500000000) := imul_px (-456060773/1250000000) (-752746571/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-676530863/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2126548721/10000000000) := imul_px (-676530863/2500000000) (-2126548721/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2461092811/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (362073443/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-7383231739/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-781354773/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (394862843858716537/19200000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1983302027737443907/96000000000000000) := imul_nn (394862843858716537/19200000000000000) (1983302027737443907/96000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1799581/1048576) (1898083/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3611/2048) (49251/1048576) (by norm_num) hx4
  have hc4r : (-2373055163/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-181111121/1250000000) := cos_encl2 _ (3611/2048) (isub (-2373055163/10000000000) (-181111121/1250000000) (imul_py (-1912026609/10000000000) (-954958761/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-230514277/5000000000) (230514277/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9714871917/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9905312577/10000000000) := sin_encl2 _ (3611/2048) (iadd (9714871917/10000000000) (9905312577/10000000000) (imul_nn (4902339343/5000000000) (613469113/625000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-89806769/10000000000) (89806769/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2373055163/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-181111121/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9714871917/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9905312577/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-839002039/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-10768927/250000000) := imul_px (-839002039/10000000000) (-10768927/250000000) hp4 hc4 (by norm_num)
  have hi4 : (57764949/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3502058263/10000000000) := imul_nn (57764949/200000000) (3502058263/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (405522693/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (63799547/200000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-4494984289/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2748779921/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (916843130782760801/38400000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4605084698850236887/192000000000000000) := imul_nn (916843130782760801/38400000000000000) (4605084698850236887/192000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (5270735/1048576) (5385009/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5203/1024) (57137/1048576) (by norm_num) hx5
  have hc5r : (1545036321/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (822399919/2000000000) := cos_encl2 _ (5203/1024) (isub (1545036321/5000000000) (822399919/2000000000) (imul_nn (359836111/1000000000) (3603711127/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-127072117/2500000000) (127072117/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9524456707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9117875279/10000000000) := sin_encl2 _ (5203/1024) (iadd (-9524456707/10000000000) (-9117875279/10000000000) (imul_py (-1865618033/2000000000) (-9314241821/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-98183271/5000000000) (98183271/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1545036321/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (822399919/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9524456707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9117875279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (3022941/40000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (9607619/78125000) := imul_nn (3022941/40000000) (9607619/78125000) hp5 hc5 (by norm_num)
  have hi5 : (-2848478139/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2229947497/10000000000) := imul_px (-2848478139/10000000000) (-2229947497/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1188913011/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2209876291/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1835865607/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-2489363709/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (3062116932909149789/115200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10253522738609560657/384000000000000000) := imul_nn (3062116932909149789/115200000000000000) (10253522738609560657/384000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (379619/262144) (411421/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (1545/1024) (15901/262144) (by norm_num) hx6
  have hc6r : (6563047/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1225084643/10000000000) := cos_encl2 _ (1545/1024) (isub (6563047/5000000000) (1225084643/10000000000) (imul_nn (61853537/1000000000) (619675367/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-151352319/2500000000) (151352319/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9924832387/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2003673923/2000000000) := sin_encl2 _ (1545/1024) (iadd (9924832387/10000000000) (2003673923/2000000000) (imul_nn (9962420347/10000000000) (1996156331/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-939699/250000000) (939699/250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (6563047/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1225084643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9924832387/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2003673923/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2736861/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (319560351/10000000000) := imul_nn (2736861/10000000000) (319560351/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (517345267/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (522653471/2000000000) := imul_nn (517345267/2500000000) (522653471/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2380562883/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4739312933/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-65926017/125000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2365460063/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (3325560444733933711/115200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (4639860591245430421/160000000000000000) := imul_nn (3325560444733933711/115200000000000000) (4639860591245430421/160000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1958199/524288) (2027209/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (973/256) (34505/524288) (by norm_num) hx7
  have hc7r : (-8307983561/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3742343051/5000000000) := cos_encl2 _ (973/256) (isub (-8307983561/10000000000) (-3742343051/5000000000) (imul_py (-7904894567/10000000000) (-985971887/1250000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-201544497/5000000000) (201544497/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-3322500907/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2795623439/5000000000) := sin_encl2 _ (973/256) (iadd (-3322500907/5000000000) (-2795623439/5000000000) (imul_py (-6124756477/10000000000) (-1222298443/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-520245337/10000000000) (520245337/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-8307983561/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3742343051/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-3322500907/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2795623439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-965255721/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-681840013/5000000000) := imul_px (-965255721/5000000000) (-681840013/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-386021829/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-509351467/5000000000) := imul_px (-386021829/2500000000) (-509351467/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (450051441/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3375632907/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1704542169/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-3384162997/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (3553765594729241809/115200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59499060832110641651/1920000000000000000) := imul_nn (3553765594729241809/115200000000000000) (59499060832110641651/1920000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (5993563/1048576) (6140837/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5925/1024) (73637/1048576) (by norm_num) hx8
  have hc8r : (4216691061/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9124780613/10000000000) := cos_encl2 _ (5925/1024) (isub (4216691061/5000000000) (9124780613/10000000000) (imul_nn (2192061041/2500000000) (8789918571/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-167431021/5000000000) (167431021/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5385646129/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2069665759/5000000000) := sin_encl2 _ (5925/1024) (iadd (-5385646129/10000000000) (-2069665759/5000000000) (imul_py (-2384183903/5000000000) (-4756609841/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-617278323/10000000000) (617278323/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (4216691061/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (9124780613/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5385646129/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2069665759/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1367091599/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1918250351/10000000000) := imul_nn (1367091599/10000000000) (1918250351/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1132193531/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-671005447/10000000000) := imul_px (-1132193531/10000000000) (-671005447/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1419643/7812500) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2646941629/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-7950362207/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1013792111/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2453337/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (938764200666500089/28800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62869186831346757043/1920000000000000000) := imul_nn (938764200666500089/28800000000000000) (62869186831346757043/1920000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (1237371/1048576) (1393285/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2569/2048) (77957/1048576) (by norm_num) hx9
  have hc9r : (2396339279/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (152721659/400000000) := cos_encl2 _ (2569/2048) (isub (2396339279/10000000000) (152721659/400000000) (imul_nn (775722717/2500000000) (1555744943/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-706551589/10000000000) (706551589/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (924602141/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2433734251/2500000000) := sin_encl2 _ (2569/2048) (iadd (924602141/1000000000) (2433734251/2500000000) (imul_nn (4738673479/5000000000) (148493929/156250000) pt21.2 hd9.1 (by norm_num)) (imul_px (-57831387/2500000000) (57831387/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2396339279/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (152721659/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (924602141/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2433734251/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (87604341/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (734782943/10000000000) := imul_nn (87604341/2500000000) (734782943/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1352048303/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1873490821/10000000000) := imul_nn (1352048303/10000000000) (1873490821/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (541890101/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6028666201/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-412394619/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2181677623/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-1507166551/10000000000) (-5418901/200000000) hM hS9 (by norm_num)
  have e2 := imul_px (-98332060279/10000000000) (-16182669521/5000000000) hT hI9 (by norm_num)
  have e3 := icmul (788439069/2500000000) (6613046487/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-48342735277/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (-5204647521/2000000000) := iadd (-48342735277/5000000000) (-5204647521/2000000000) (iadd (-9983922683/1000000000) (-8159071023/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16077954559/5000000000) (89842826047/10000000000) hT hS9 (by norm_num)
  have f2 := imul_nx (136354851/5000000000) (412394619/2500000000) hM hI9 (by norm_num)
  have f3 := icmul (12168434727/10000000000) (16861417389/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (13644913253/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (38700840809/5000000000) := isub (13644913253/10000000000) (38700840809/5000000000) (isub (15253165321/5000000000) (17914023269/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-22961967/1250000000) (-4380217/1000000000) hM hr9 (by norm_num)
  have u2 := imul_nn (20057730467/10000000000) (6979973029/2500000000) hT hi9 (by norm_num)
  have hY := iadd (19874034731/10000000000) (13938044973/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5198465929/10000000000) (2737544837/2500000000) hT hr9 (by norm_num)
  have v2 := imul_py (-234186353/5000000000) (-169006037/10000000000) hM hi9 (by norm_num)
  have hYI := isub (2683735983/5000000000) (5709276027/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-7/32) (-3/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-555765902371/2500000000) (-1100865177107/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (37087673611/5000000000) (28613/2560) hT h2s (by norm_num)
  have g1 := imul_py (-81673461073/5000000000) (-9644056837/1250000000) hw hr9 (by norm_num)
  have g2 := imul_nn (10028865233/10000000000) (20939919087/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-153318056913/10000000000) (-56212535609/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (649808241/2500000000) (8212634511/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_py (-416488926687/10000000000) (-297684578907/10000000000) hw hi9 (by norm_num)
  have hZI := isub (300283811871/10000000000) (212350780599/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-56021563583/5000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (-3648074141/1000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10716042891/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (39325183749/5000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3648074141/1000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_neg (d := (3648074141/1000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (10716042891/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (3/4) (7/8) (28613/1920) (3228779/16777216) (3648074141/1000000000) (10716042891/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (28613/1920) ≤ t) (h4 : t ≤ (21557/1440)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28613/1920) ≤ t ∧ t ≤ (21557/1440) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (3305503379555844597/320000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (7471086885674949269/720000000000000000) := imul_nn (3305503379555844597/320000000000000000) (7471086885674949269/720000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4242877/1048576) (4292163/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8335/2048) (24643/1048576) (by norm_num) hx2
  have hc2r : (-3090324857/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1160541719/2000000000) := cos_encl2 _ (8335/2048) (isub (-3090324857/5000000000) (-1160541719/2000000000) (imul_py (-2996253297/5000000000) (-1198170343/2000000000) pt24.1 hd2.1 (by norm_num)) (imul_nx (-2351789/125000000) (2351789/125000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-15911029/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-786257149/1000000000) := sin_encl2 _ (8335/2048) (iadd (-15911029/19531250) (-786257149/1000000000) (imul_py (-500350911/625000000) (-4001701881/5000000000) pt24.2 hd2.1 (by norm_num)) (imul_nx (-8802017/625000000) (8802017/625000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3090324857/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1160541719/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-15911029/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-786257149/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-229689831/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-395493537/1250000000) := imul_px (-229689831/625000000) (-395493537/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-4843907579/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4287096149/10000000000) := imul_px (-4843907579/10000000000) (-4287096149/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (395310169/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (854506463/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-4843907579/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4287096149/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15717296707816982057/960000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (23682785106837611443/1440000000000000000) := imul_nn (15717296707816982057/960000000000000000) (23682785106837611443/1440000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1995197/524288) (2034243/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (3935/1024) (19523/524288) (by norm_num) hx3
  have hc3r : (-7881034269/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7395287779/10000000000) := cos_encl2 _ (3935/1024) (isub (-7881034269/10000000000) (-7395287779/10000000000) (imul_py (-1910202431/2500000000) (-1908878081/2500000000) pt25.1 hd3.1 (by norm_num)) (imul_nx (-48044909/2000000000) (48044909/2000000000) pt25.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-841965703/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-154055219/250000000) := sin_encl2 _ (3935/1024) (iadd (-841965703/1250000000) (-154055219/250000000) (imul_py (-6451203513/10000000000) (-6446730871/10000000000) pt25.2 hd3.1 (by norm_num)) (imul_nx (-284522111/10000000000) (284522111/10000000000) pt25.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7881034269/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7395287779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-841965703/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-154055219/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3457342721/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2827963601/10000000000) := imul_px (-3457342721/10000000000) (-2827963601/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2954905557/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1178216629/5000000000) := imul_px (-2954905557/10000000000) (-1178216629/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2867619983/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4008088103/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-487425821/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-6643529407/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (6611006759116124209/320000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1494217377134032723/72000000000000000) := imul_nn (6611006759116124209/320000000000000000) (1494217377134032723/72000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (948659/524288) (997965/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1901/1024) (24653/524288) (by norm_num) hx4
  have hc4r : (-3268966909/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2363521907/10000000000) := cos_encl2 _ (1901/1024) (isub (-3268966909/10000000000) (-2363521907/10000000000) (imul_py (-704450497/2500000000) (-703671707/2500000000) pt26.1 hd4.1 (by norm_num)) (imul_px (-451164921/10000000000) (451164921/10000000000) pt26.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (9451684217/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9727288143/10000000000) := sin_encl2 _ (1901/1024) (iadd (9451684217/10000000000) (9727288143/10000000000) (imul_nn (383367301/400000000) (1918957967/2000000000) pt26.2 hd4.1 (by norm_num)) (imul_nx (-33124577/2500000000) (33124577/2500000000) pt26.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-3268966909/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2363521907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (9451684217/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9727288143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-577877401/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-351339481/5000000000) := imul_px (-577877401/5000000000) (-351339481/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2810001313/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (687823419/2000000000) := imul_nn (2810001313/10000000000) (687823419/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1711865181/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3305409141/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-4988811823/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-400551539/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (15350282329483402457/640000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (3469465307836107943/144000000000000000) := imul_nn (15350282329483402457/640000000000000000) (3469465307836107943/144000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (84131/16384) (85917/16384) hx5r (by norm_num)
  have hd5 := dtrig _ (2657/512) (893/16384) (by norm_num) hx5
  have hc5r : (820144511/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5075919057/10000000000) := cos_encl2 _ (2657/512) (isub (820144511/2000000000) (5075919057/10000000000) (imul_nn (286556913/625000000) (1147932751/2500000000) pt27.1 hd5.1 (by norm_num)) (imul_nx (-484188053/10000000000) (484188053/10000000000) pt27.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-913373767/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4310001721/5000000000) := sin_encl2 _ (2657/512) (iadd (-913373767/1000000000) (-4310001721/5000000000) (imul_py (-8883468151/10000000000) (-8870272961/10000000000) pt27.2 hd5.1 (by norm_num)) (imul_px (-250269519/10000000000) (250269519/10000000000) pt27.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (820144511/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (5075919057/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-913373767/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4310001721/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1002908651/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1518054511/10000000000) := imul_nn (1002908651/10000000000) (1518054511/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2731625843/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2108183597/10000000000) := imul_px (-2731625843/10000000000) (-2108183597/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (339346729/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1205865913/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-3860218833/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5312595909/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (51267613692995613173/1920000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (7724991775633673473/288000000000000000) := imul_nn (51267613692995613173/1920000000000000000) (7724991775633673473/288000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (102835/65536) (110797/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (1669/1024) (3981/65536) (by norm_num) hx6
  have hc6r : (-1196913441/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (678429/400000000) := cos_encl2 _ (1669/1024) (isub (-1196913441/10000000000) (678429/400000000) (imul_py (-73815139/1250000000) (-147357901/2500000000) pt28.1 hd6.1 (by norm_num)) (imul_px (-606392329/10000000000) (606392329/10000000000) pt28.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9928259943/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5009210181/5000000000) := sin_encl2 _ (1669/1024) (iadd (9928259943/10000000000) (5009210181/5000000000) (imul_nn (996413129/1000000000) (1996509803/2000000000) pt28.2 hd6.1 (by norm_num)) (imul_nx (-35871347/10000000000) (35871347/10000000000) pt28.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1196913441/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (678429/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9928259943/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5009210181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-312211961/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1106041/2500000000) := imul_px (-312211961/10000000000) (1106041/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (517523933/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (163330037/625000000) := imul_nn (517523933/2500000000) (163330037/625000000) hp6 hs6 (by norm_num)
  have hS6 : (2402561871/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (603485977/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2825170967/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2699315317/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55678327094892946327/1920000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3495665423600382469/120000000000000000) := imul_nn (55678327094892946327/1920000000000000000) (3495665423600382469/120000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2027099/524288) (2096037/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (8053/2048) (34469/524288) (by norm_num) hx7
  have hc7r : (-468869277/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-655217427/1000000000) := cos_encl2 _ (8053/2048) (isub (-468869277/625000000) (-655217427/1000000000) (imul_py (-7034642857/10000000000) (-1403887969/2000000000) pt29.1 hd7.1 (by norm_num)) (imul_nx (-18690623/400000000) (18690623/400000000) pt29.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-7569794467/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1657364417/2500000000) := sin_encl2 _ (8053/2048) (iadd (-7569794467/10000000000) (-1657364417/2500000000) (imul_py (-1776826523/2500000000) (-7091946043/10000000000) pt29.2 hd7.1 (by norm_num)) (imul_nx (-3699907/80000000) (3699907/80000000) pt29.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-468869277/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-655217427/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-7569794467/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1657364417/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1743205191/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1193780081/10000000000) := imul_px (-1743205191/10000000000) (-1193780081/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-439744937/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1207860809/10000000000) := imul_px (-439744937/2500000000) (-1207860809/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (16483917/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (726821547/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-3704660841/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1953588063/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59499060832058394313/1920000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (44826521314011431939/1440000000000000000) := imul_nn (59499060832058394313/1920000000000000000) (44826521314011431939/1440000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1535207/262144) (1572121/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (6069/1024) (18457/262144) (by norm_num) hx8
  have hc8r : (9102591887/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1202145827/1250000000) := cos_encl2 _ (6069/1024) (isub (9102591887/10000000000) (1202145827/1250000000) (imul_nn (1869653/2000000) (9371493503/10000000000) pt30.1 hd8.1 (by norm_num)) (imul_nx (-245673113/10000000000) (245673113/10000000000) pt30.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2074555917/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2820809427/10000000000) := sin_encl2 _ (6069/1024) (iadd (-2074555917/5000000000) (-2820809427/10000000000) (imul_py (-3489284961/10000000000) (-34806363/100000000) pt30.2 hd8.1 (by norm_num)) (imul_px (-659826873/10000000000) (659826873/10000000000) pt30.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (9102591887/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (1202145827/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2074555917/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2820809427/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (184446713/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (25272023/125000000) := imul_nn (184446713/1250000000) (25272023/125000000) hp8 hc8 (by norm_num)
  have hi8 : (-87224401/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-228633353/5000000000) := imul_px (-87224401/1000000000) (-228633353/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (133433149/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (226234783/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2070391423/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-272777677/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-706983697/5000000000) (-133433149/5000000000) hM hS8 (by norm_num)
  have e2 := imul_px (-123976188627/10000000000) (-65041563933/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (184446713/156250000) (25272023/15625000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (-113585566389/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (-49134335511/10000000000) := iadd (-113585566389/10000000000) (-49134335511/10000000000) (iadd (-125390156021/10000000000) (-65308430231/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7954005609/2500000000) (21167288269/2500000000) hT hS8 (by norm_num)
  have f2 := imul_nx (272777677/5000000000) (2070391423/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (-87224401/125000000) (-228633353/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (33403764661/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (45550774901/5000000000) := isub (33403764661/10000000000) (45550774901/5000000000) (isub (29745631013/10000000000) (42061798861/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-25272023/500000000) (-184446713/10000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-522304559/400000000) (-3407232359/5000000000) hT hi8 (by norm_num)
  have hY := iadd (-2712610887/2000000000) (-6998911431/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (21989890829/10000000000) (15133027773/5000000000) hT hr8 (by norm_num)
  have v2 := imul_nx (28579169/5000000000) (218061003/10000000000) hM hi8 (by norm_num)
  have hYI := isub (10885914913/5000000000) (3776112151/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-7/32) (-3/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2243238083527/10000000000) (-2221813609483/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (74513020833/10000000000) (112276041667/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-453529315531/10000000000) (-163922486867/5000000000) hw hr8 (by norm_num)
  have g2 := imul_px (-4896605241/5000000000) (-3407232359/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (-463322526013/10000000000) (-331252206093/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (5497472707/5000000000) (22699541659/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (20319227811/2000000000) (195665098137/10000000000) hw hi8 (by norm_num)
  have hZI := isub (-184670152723/10000000000) (-19724149349/2500000000) g3 g4 (by norm_num)
  have hPR2 : (-114912386987/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (-22901676053/5000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2046958579/1250000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (79393795333/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (22901676053/5000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_neg (d := (22901676053/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (2046958579/1250000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (3/4) (7/8) (21557/1440) (1763489/8388608) (22901676053/5000000000) (2046958579/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (8545/576) ≤ t) (h4 : t ≤ (21557/1440)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (8545/576) ≤ t ∧ t ≤ (21557/1440) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp32 rp33 h1 h2
  have hx2r : (65810473976408607/6400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (7471086885674949269/720000000000000000) := imul_nn (65810473976408607/6400000000000000) (7471086885674949269/720000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4193725/1048576) (4292163/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8287/2048) (49219/1048576) (by norm_num) hx2
  have hc2r : (-1636888691/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-232103569/400000000) := cos_encl2 _ (8287/2048) (isub (-1636888691/2500000000) (-232103569/400000000) (imul_py (-772309399/1250000000) (-6171668797/10000000000) pt31.1 hd2.1 (by norm_num)) (imul_nx (-92269893/2500000000) (92269893/2500000000) pt31.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-8152990159/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1891076613/2500000000) := sin_encl2 _ (8287/2048) (iadd (-8152990159/10000000000) (-1891076613/2500000000) (imul_py (-7862979353/10000000000) (-3927158629/5000000000) pt31.2 hd2.1 (by norm_num)) (imul_nx (-145005403/5000000000) (145005403/5000000000) pt31.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1636888691/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-232103569/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-8152990159/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1891076613/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1785040187/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-18133087/62500000) := imul_px (-1785040187/5000000000) (-18133087/62500000) hp2 hc2 (by norm_num)
  have hi2 : (-69460163/156250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-945538081/2500000000) := imul_px (-69460163/156250000) (-945538081/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3214959813/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (44366913/62500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-69460163/156250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-945538081/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp35 rp36 h1 h2
  have hx3r : (938764200666103601/57600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (23682785106837611443/1440000000000000000) := imul_nn (938764200666103601/57600000000000000) (23682785106837611443/1440000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1956285/524288) (2034243/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (3897/1024) (38979/524288) (by norm_num) hx3
  have hc3r : (-4166556539/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-739491187/1000000000) := cos_encl2 _ (3897/1024) (isub (-4166556539/5000000000) (-739491187/1000000000) (imul_py (-3937447207/5000000000) (-3926565267/5000000000) pt34.1 hd3.1 (by norm_num)) (imul_nx (-57277333/1250000000) (57277333/1250000000) pt34.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-6748752601/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5560776769/10000000000) := sin_encl2 _ (3897/1024) (iadd (-6748752601/10000000000) (-5560776769/10000000000) (imul_py (-6163281429/10000000000) (-6146247941/10000000000) pt34.2 hd3.1 (by norm_num)) (imul_nx (-146367793/2500000000) (146367793/2500000000) pt34.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4166556539/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-739491187/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-6748752601/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-5560776769/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-199161949/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1232484797/5000000000) := imul_px (-199161949/625000000) (-1232484797/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-103229203/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-926795741/5000000000) := imul_px (-103229203/400000000) (-926795741/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1621664221/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2316868243/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-7026180507/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-2817871903/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4r : (394862843858716537/19200000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1494217377134032723/72000000000000000) := imul_nn (394862843858716537/19200000000000000) (1494217377134032723/72000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1799581/1048576) (1996387/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3707/2048) (98403/1048576) (by norm_num) hx4
  have hc4r : (-820392621/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1447713579/10000000000) := cos_encl2 _ (3707/2048) (isub (-820392621/2500000000) (-1447713579/10000000000) (imul_py (-2369859737/10000000000) (-1179712163/5000000000) pt37.1 hd4.1 (by norm_num)) (imul_px (-911710747/10000000000) (911710747/10000000000) pt37.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (590622071/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4968764407/5000000000) := sin_encl2 _ (3707/2048) (iadd (590622071/625000000) (4968764407/5000000000) (imul_nn (4836175617/5000000000) (2428782679/2500000000) pt37.2 hd4.1 (by norm_num)) (imul_nx (-111199049/5000000000) (111199049/5000000000) pt37.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-820392621/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1447713579/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (590622071/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4968764407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-487808649/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-180964111/5000000000) := imul_px (-487808649/5000000000) (-180964111/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2362487157/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (738611669/2500000000) := imul_nn (2362487157/10000000000) (738611669/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (283463893/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (533976033/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-93273867/200000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-268129713/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp41 rp42 h1 h2
  have hx5r : (916843130782760801/38400000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (3469465307836107943/144000000000000000) := imul_nn (916843130782760801/38400000000000000) (3469465307836107943/144000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (82355/16384) (85917/16384) hx5r (by norm_num)
  have hd5 := dtrig _ (10517/2048) (1781/16384) (by norm_num) hx5
  have hc5r : (3088214447/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2547516901/5000000000) := cos_encl2 _ (10517/2048) (isub (3088214447/10000000000) (2547516901/5000000000) (imul_nn (4079501167/10000000000) (2051873541/5000000000) pt40.1 hd5.1 (by norm_num)) (imul_nx (-3097771/31250000) (3097771/31250000) pt40.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-9565262049/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8619199551/10000000000) := sin_encl2 _ (10517/2048) (iadd (-9565262049/10000000000) (-8619199551/10000000000) (imul_py (-9119169913/10000000000) (-9065291687/10000000000) pt40.2 hd5.1 (by norm_num)) (imul_px (-55761517/1250000000) (55761517/1250000000) pt40.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (3088214447/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2547516901/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-9565262049/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8619199551/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (154410621/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (311521911/2500000000) := imul_nn (154410621/2500000000) (311521911/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-2339367179/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1723838779/10000000000) := imul_px (-2339367179/10000000000) (-1723838779/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (721338407/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1379473977/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7003060529/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-4405135909/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp44 rp45 h1 h2
  have hx6r : (3062116932909149789/115200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (7724991775633673473/288000000000000000) := imul_nn (3062116932909149789/115200000000000000) (7724991775633673473/288000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (379619/262144) (443165/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (1607/1024) (31773/262144) (by norm_num) hx6
  have hc6r : (-1197545853/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (613323179/5000000000) := cos_encl2 _ (1607/1024) (isub (-1197545853/10000000000) (613323179/5000000000) (imul_nn (14496617/10000000000) (912743/625000000) pt43.1 hd6.1 (by norm_num)) (imul_px (-121204247/1000000000) (121204247/1000000000) pt43.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (4962383427/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10001759393/10000000000) := sin_encl2 _ (1607/1024) (iadd (4962383427/5000000000) (10001759393/10000000000) (imul_nn (992653691/1000000000) (9999989337/10000000000) pt43.2 hd6.1 (by norm_num)) (imul_px (-221257/1250000000) (221257/1250000000) pt43.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1197545853/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (613323179/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (4962383427/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (10001759393/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1997561/80000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (127881373/5000000000) := imul_px (-1997561/80000000) (127881373/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1654126231/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (417084749/2000000000) := imul_nn (1654126231/10000000000) (417084749/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2635658503/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2886829327/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2674467149/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-579928041/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-180426833/2500000000) (0) hM hS6 (by norm_num)
  have e2 := imul_px (-80074289349/10000000000) (-8603272761/2500000000) hT hI6 (by norm_num)
  have e3 := icmul (-5992683/40000000) (383644119/2500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (-82294167431/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (-4109814321/1250000000) := iadd (-82294167431/10000000000) (-4109814321/1250000000) (iadd (-80795996681/10000000000) (-8603272761/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (39100176923/10000000000) (21608117987/2500000000) hT hS6 (by norm_num)
  have f2 := imul_nx (0) (167154197/2500000000) hM hI6 (by norm_num)
  have f3 := icmul (4962378693/5000000000) (1251254247/1000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (5183803533/2000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (38253857281/5000000000) := isub (5183803533/2000000000) (38253857281/5000000000) (isub (7686312027/2000000000) (21608117987/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-3996293/1250000000) (31211891/10000000000) hM hr6 (by norm_num)
  have u2 := imul_nn (12269538753/5000000000) (6243816621/2000000000) hT hi6 (by norm_num)
  have hY := iadd (12253553581/5000000000) (7812573749/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1868985351/5000000000) (3828803831/10000000000) hT hr6 (by norm_num)
  have v2 := imul_py (-260677969/10000000000) (0) hM hi6 (by norm_num)
  have hYI := isub (-1868985351/5000000000) (20447409/50000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2242300583527/10000000000) (-1100396427107/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (111263020833/10000000000) (149701388889/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-57349695461/10000000000) (1119783049/200000000) hw hr6 (by norm_num)
  have g2 := imul_nn (1840430813/1000000000) (6243816621/2000000000) hwi hi6 (by norm_num)
  have hZ := iadd (-38945387331/10000000000) (17441647111/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1868985351/5000000000) (3828803831/10000000000) hwi hr6 (by norm_num)
  have g4 := imul_py (-14612959001/312500000) (-72807783783/2000000000) hw hi6 (by norm_num)
  have hZI := isub (360300948213/10000000000) (471443491863/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-98460223087/10000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (-8784168531/2000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (28878456601/10000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (84924526189/10000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8784168531/2000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_neg (d := (8784168531/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (28878456601/10000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (7/8) (1) (21557/1440) (3498145/16777216) (8784168531/2000000000) (28878456601/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (21557/1440) ≤ t) (h4 : t ≤ (86617/5760)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21557/1440) ≤ t ∧ t ≤ (86617/5760) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp47 rp48 h1 h2
  have hx2r : (830120765072814711/80000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (30019164669318879289/2880000000000000000) := imul_nn (830120765072814711/80000000000000000) (30019164669318879289/2880000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4292095/1048576) (4341249/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8431/2048) (24577/1048576) (by norm_num) hx2
  have hc2r : (-5804813001/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-676905343/1250000000) := cos_encl2 _ (8431/2048) (isub (-5804813001/10000000000) (-676905343/1250000000) (imul_py (-2805399231/5000000000) (-5609257283/10000000000) pt46.1 hd2.1 (by norm_num)) (imul_nx (-194014539/10000000000) (194014539/10000000000) pt46.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1681825057/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8143834703/10000000000) := sin_encl2 _ (8431/2048) (iadd (-1681825057/2000000000) (-8143834703/10000000000) (imul_py (-1655523369/2000000000) (-8275343143/10000000000) pt46.2 hd2.1 (by norm_num)) (imul_nx (-3287711/250000000) (3287711/250000000) pt46.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-5804813001/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-676905343/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1681825057/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8143834703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-820924721/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3666810321/10000000000) := imul_px (-820924721/2000000000) (-3666810321/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1189230183/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1378603811/2500000000) := imul_px (-1189230183/2000000000) (-1378603811/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1179075279/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6333189679/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1189230183/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1378603811/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp50 rp51 h1 h2
  have hx3r : (11841392553399178073/720000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (95158500607642686383/5760000000000000000) := imul_nn (11841392553399178073/720000000000000000) (95158500607642686383/5760000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (4068243/1048576) (4146285/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4011/1024) (39021/1048576) (by norm_num) hx3
  have hc3r : (-1850476997/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6875975519/10000000000) := cos_encl2 _ (4011/1024) (isub (-1850476997/2500000000) (-6875975519/10000000000) (imul_py (-892676771/1250000000) (-7136469339/10000000000) pt49.1 hd3.1 (by norm_num)) (imul_nx (-13024691/500000000) (13024691/500000000) pt49.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-90822129/125000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3364705929/5000000000) := sin_encl2 _ (4011/1024) (iadd (-90822129/125000000) (-3364705929/5000000000) (imul_py (-140000291/200000000) (-1748791907/2500000000) pt49.2 hd3.1 (by norm_num)) (imul_nx (-26575577/1000000000) (26575577/1000000000) pt49.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1850476997/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6875975519/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-90822129/125000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3364705929/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4273494817/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3706410469/10000000000) := imul_px (-4273494817/10000000000) (-3706410469/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-167795827/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-3627407121/10000000000) := imul_px (-167795827/400000000) (-3627407121/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (810940789/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (262677921/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1014104659/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-1828364473/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp53 rp54 h1 h2
  have hx4r : (4980724590440229601/240000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (6003832933859930063/288000000000000000) := imul_nn (4980724590440229601/240000000000000000) (6003832933859930063/288000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1995755/1048576) (2094101/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1997/1024) (49173/1048576) (by norm_num) hx4
  have hc4r : (-827844923/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3263948221/10000000000) := cos_encl2 _ (1997/1024) (isub (-827844923/2000000000) (-3263948221/10000000000) (imul_py (-1851811309/5000000000) (-1849775109/5000000000) pt52.1 hd4.1 (by norm_num)) (imul_px (-435601997/10000000000) (435601997/10000000000) pt52.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1820995739/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1182819431/1250000000) := sin_encl2 _ (1997/1024) (iadd (1820995739/2000000000) (1182819431/1250000000) (imul_nn (9278660179/10000000000) (2322218491/2500000000) pt52.2 hd4.1 (by norm_num)) (imul_nx (-43420371/2500000000) (43420371/2500000000) pt52.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-827844923/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3263948221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1820995739/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1182819431/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-2069612801/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-74826319/500000000) := imul_px (-2069612801/10000000000) (-74826319/500000000) hp4 hc4 (by norm_num)
  have hi4 : (4174649807/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4731278853/10000000000) := imul_nn (4174649807/10000000000) (4731278853/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (-447731223/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (113025283/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5966396783/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-551317939/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp56 rp57 h1 h2
  have hx5r : (11564884359440593673/480000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (13940468366138152883/576000000000000000) := imul_nn (11564884359440593673/480000000000000000) (13940468366138152883/576000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (5498681/1048576) (5612743/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (10851/2048) (57031/1048576) (by norm_num) hx5
  have hc5r : (5068577703/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (186971271/312500000) := cos_encl2 _ (10851/2048) (isub (5068577703/10000000000) (186971271/312500000) (imul_nn (2760869793/5000000000) (5529918789/10000000000) pt55.1 hd5.1 (by norm_num)) (imul_nx (-453161883/10000000000) (453161883/10000000000) pt55.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-8632633183/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1603755233/2000000000) := sin_encl2 _ (10851/2048) (iadd (-8632633183/10000000000) (-1603755233/2000000000) (imul_py (-833186643/1000000000) (-4159771459/5000000000) pt55.2 hd5.1 (by norm_num)) (imul_px (-300766753/10000000000) (300766753/10000000000) pt55.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (5068577703/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (186971271/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-8632633183/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1603755233/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (512454493/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1337858029/5000000000) := imul_nn (512454493/2500000000) (1337858029/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1930316211/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-202682987/625000000) := imul_px (-1930316211/5000000000) (-202682987/625000000) hp5 hs5 (by norm_num)
  have hS5 : (1602086749/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (475746111/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1965405841/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-956683913/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp59 rp60 h1 h2
  have hx6r : (38624958878129047397/1440000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (31039365989240705813/1152000000000000000) := imul_nn (38624958878129047397/1440000000000000000) (31039365989240705813/1152000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (1771903/1048576) (1899137/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3585/2048) (63617/1048576) (by norm_num) hx6
  have hc6r : (-2384195369/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29676131/250000000) := cos_encl2 _ (3585/2048) (isub (-2384195369/10000000000) (-29676131/250000000) (imul_py (-1787264963/10000000000) (-891987823/5000000000) pt58.1 hd6.1 (by norm_num)) (imul_px (-298465203/5000000000) (298465203/5000000000) pt58.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (4856223457/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9947421139/10000000000) := sin_encl2 _ (3585/2048) (iadd (4856223457/5000000000) (9947421139/10000000000) (imul_nn (9820880099/10000000000) (4919493977/5000000000) pt58.2 hd6.1 (by norm_num)) (imul_nx (-21686637/2000000000) (21686637/2000000000) pt58.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-2384195369/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-29676131/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (4856223457/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9947421139/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-243336001/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-43326841/1000000000) := imul_px (-243336001/2500000000) (-43326841/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (221563609/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4061019009/10000000000) := imul_nn (221563609/625000000) (4061019009/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (125748549/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1686350239/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-6282011461/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-718490459/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp62 rp63 h1 h2
  have hx7r : (41947985083165248103/1440000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (14045741615066768489/480000000000000000) := imul_nn (41947985083165248103/1440000000000000000) (14045741615066768489/480000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (4191921/1048576) (4329807/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4161/1024) (68943/1048576) (by norm_num) hx7
  have hc7r : (-3283526669/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-22025157/40000000) := cos_encl2 _ (4161/1024) (isub (-3283526669/5000000000) (-22025157/40000000) (imul_py (-1208640483/2000000000) (-6030140173/10000000000) pt61.1 hd7.1 (by norm_num)) (imul_nx (-523850923/10000000000) (523850923/10000000000) pt61.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-836475071/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7552858259/10000000000) := sin_encl2 _ (4161/1024) (iadd (-836475071/1000000000) (-7552858259/10000000000) (imul_py (-995926897/1250000000) (-7950193793/10000000000) pt61.2 hd7.1 (by norm_num)) (imul_nx (-198667767/5000000000) (198667767/5000000000) pt61.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3283526669/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-22025157/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-836475071/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-7552858259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-9695757/39062500) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-921427587/5000000000) := imul_px (-9695757/39062500) (-921427587/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3161579789/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-505560943/2000000000) := imul_px (-3161579789/10000000000) (-505560943/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (-1853371047/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (191230663/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7554873/8000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-612025701/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp65 rp66 h1 h2
  have hx8r : (44826521313972068857/1440000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (180114988015759530559/5760000000000000000) := imul_nn (44826521313972068857/1440000000000000000) (180114988015759530559/5760000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3143925/524288) (3217675/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (12425/2048) (36875/524288) (by norm_num) hx8
  have hc8r : (1198987847/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9917943461/10000000000) := cos_encl2 _ (12425/2048) (isub (1198987847/1250000000) (9917943461/10000000000) (imul_nn (974284427/1000000000) (9767001967/10000000000) pt64.1 hd8.1 (by norm_num)) (imul_nx (-75470747/5000000000) (75470747/5000000000) pt64.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-113321213/400000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1453827711/10000000000) := sin_encl2 _ (12425/2048) (iadd (-113321213/400000000) (-1453827711/10000000000) (imul_py (-2146083079/10000000000) (-2140774957/10000000000) pt64.2 hd8.1 (by norm_num)) (imul_px (-343473623/5000000000) (343473623/5000000000) pt64.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1198987847/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (9917943461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-113321213/400000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1453827711/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2977943597/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (3506523957/10000000000) := imul_nn (2977943597/10000000000) (3506523957/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1001627883/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-90272327/2000000000) := imul_px (-1001627883/10000000000) (-90272327/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (22491451/200000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5036369261/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-10445219133/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1314323729/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp68 rp69 h1 h2
  have hx9r : (11841392553404179297/360000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (190317001215208543487/5760000000000000000) := imul_nn (11841392553404179297/360000000000000000) (190317001215208543487/5760000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (1548565/1048576) (1704683/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (3177/2048) (78059/1048576) (by norm_num) hx9
  have hc9r : (-274786099/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (939542263/10000000000) := cos_encl2 _ (3177/2048) (isub (-274786099/5000000000) (939542263/10000000000) (imul_nn (97357259/5000000000) (195255547/10000000000) pt67.1 hd9.1 (by norm_num)) (imul_px (-186071679/2500000000) (186071679/2500000000) pt67.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (497792739/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2002525793/2000000000) := sin_encl2 _ (3177/2048) (iadd (497792739/500000000) (2002525793/2000000000) (imul_nn (9970390163/10000000000) (4999046791/5000000000) pt67.2 hd9.1 (by norm_num)) (imul_px (-14535383/10000000000) (14535383/10000000000) pt67.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-274786099/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (939542263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (497792739/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2002525793/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-183190821/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (39147613/1250000000) := imul_px (-183190821/10000000000) (39147613/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (2892789851/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (166877229/500000000) := imul_nn (2892789851/10000000000) (166877229/500000000) hp9 hs9 (by norm_num)
  have hS9 : (941381729/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1069910033/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-3776214641/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-646814813/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp71 rp72 h1 h2
  have hx10r : (4963682684965247227/144000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (33240502166657090791/960000000000000000) := imul_nn (4963682684965247227/144000000000000000) (33240502166657090791/960000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (3202423/1048576) (3365513/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (3207/1024) (81545/1048576) (by norm_num) hx10
  have hc10r : (-10007111459/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-311303101/312500000) := cos_encl2 _ (3207/1024) (isub (-10007111459/10000000000) (-311303101/312500000) (imul_py (-9999524037/10000000000) (-4984643327/5000000000) pt70.1 hd10.1 (by norm_num)) (imul_px (-3793711/5000000000) (3793711/5000000000) pt70.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-340183061/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10940029/125000000) := sin_encl2 _ (3207/1024) (iadd (-340183061/5000000000) (10940029/125000000) (imul_nn (19454117/2000000000) (97565613/10000000000) pt70.2 hd10.1 (by norm_num)) (imul_nx (-777636707/10000000000) (777636707/10000000000) pt70.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-10007111459/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-311303101/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-340183061/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (10940029/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-3164527971/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2727929631/10000000000) := imul_px (-3164527971/10000000000) (-2727929631/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-215150759/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (69190851/2500000000) := imul_px (-215150759/10000000000) (69190851/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (-1111573121/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1310810267/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7767580041/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2957310661/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_nx (-1310810267/10000000000) (1111573121/10000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-23361266681/2000000000) (-11067837833/2500000000) hT hI10 (by norm_num)
  have e3 := icmul (-3164527971/1000000000) (-2727929631/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-74881211691/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (-70439074521/10000000000) := iadd (-74881211691/5000000000) (-70439074521/10000000000) (iadd (-14764642959/1250000000) (-43159778211/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-33430947577/10000000000) (39423073923/10000000000) hT hS10 (by norm_num)
  have f2 := imul_nx (646911707/5000000000) (3883790021/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (-215150759/1000000000) (69190851/250000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (-20041185819/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (40280758099/10000000000) := isub (-20041185819/5000000000) (40280758099/10000000000) (isub (-18657368799/5000000000) (38129250509/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1193469213/10000000000) (791131993/5000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-808841723/2500000000) (4161877737/10000000000) hT hi10 (by norm_num)
  have hY := iadd (-2041897679/10000000000) (5744141723/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-23793569381/5000000000) (-8167497091/2000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (-69190851/5000000000) (5378769/500000000) hM hi10 (by norm_num)
  have hYI := isub (-23847357071/5000000000) (-40699103753/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-283016097043/1250000000) (-1121619041763/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (9398546007/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (611939563743/10000000000) (716489884269/10000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-202210431/5000000000) (260117359/5000000000) hwi hi10 (by norm_num)
  have hZ := iadd (611535142881/10000000000) (717010118987/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2974196173/5000000000) (0) hwi hr10 (by norm_num)
  have g4 := imul_nx (-15665699681/2500000000) (48712902471/10000000000) hw hi10 (by norm_num)
  have hZI := isub (-54661294817/10000000000) (15665699681/2500000000) g3 g4 (by norm_num)
  have hPR2 : (-73769184027/5000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (-15860760339/2500000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-20188330553/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (1616257629/250000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15860760339/2500000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_neg (d := (15860760339/2500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 10 σ t (1/2) (9/16) (86617/5760) (331589/1048576) (15860760339/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (21557/1440) ≤ t) (h4 : t ≤ (86617/5760)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21557/1440) ≤ t ∧ t ≤ (86617/5760) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp73 rp74 h1 h2
  have hx2r : (830120765072814711/80000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (30019164669318879289/2880000000000000000) := imul_nn (830120765072814711/80000000000000000) (30019164669318879289/2880000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4292095/1048576) (4341249/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8431/2048) (24577/1048576) (by norm_num) hx2
  have hc2r : (-5804813001/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-676905343/1250000000) := cos_encl2 _ (8431/2048) (isub (-5804813001/10000000000) (-676905343/1250000000) (imul_py (-2805399231/5000000000) (-5609257283/10000000000) pt46.1 hd2.1 (by norm_num)) (imul_nx (-194014539/10000000000) (194014539/10000000000) pt46.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1681825057/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8143834703/10000000000) := sin_encl2 _ (8431/2048) (iadd (-1681825057/2000000000) (-8143834703/10000000000) (imul_py (-1655523369/2000000000) (-8275343143/10000000000) pt46.2 hd2.1 (by norm_num)) (imul_nx (-3287711/250000000) (3287711/250000000) pt46.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-5804813001/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-676905343/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1681825057/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8143834703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-157224033/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1755674817/5000000000) := imul_px (-157224033/400000000) (-1755674817/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-5694053327/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-330038887/625000000) := imul_px (-5694053327/10000000000) (-330038887/625000000) hp2 hs2 (by norm_num)
  have hS2 : (242775967/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3244325183/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5694053327/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-330038887/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp75 rp76 h1 h2
  have hx3r : (11841392553399178073/720000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (95158500607642686383/5760000000000000000) := imul_nn (11841392553399178073/720000000000000000) (95158500607642686383/5760000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (4068243/1048576) (4146285/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4011/1024) (39021/1048576) (by norm_num) hx3
  have hc3r : (-1850476997/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6875975519/10000000000) := cos_encl2 _ (4011/1024) (isub (-1850476997/2500000000) (-6875975519/10000000000) (imul_py (-892676771/1250000000) (-7136469339/10000000000) pt49.1 hd3.1 (by norm_num)) (imul_nx (-13024691/500000000) (13024691/500000000) pt49.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-90822129/125000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3364705929/5000000000) := sin_encl2 _ (4011/1024) (iadd (-90822129/125000000) (-3364705929/5000000000) (imul_py (-140000291/200000000) (-1748791907/2500000000) pt49.2 hd3.1 (by norm_num)) (imul_nx (-26575577/1000000000) (26575577/1000000000) pt49.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1850476997/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6875975519/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-90822129/125000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3364705929/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1994955069/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1730228211/5000000000) := imul_px (-1994955069/5000000000) (-1730228211/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-3916526753/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-211668479/625000000) := imul_px (-3916526753/10000000000) (-211668479/625000000) hp3 hs3 (by norm_num)
  have hS3 : (2079489037/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (378524243/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-120132251/125000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-270853683/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp77 rp78 h1 h2
  have hx4r : (4980724590440229601/240000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (6003832933859930063/288000000000000000) := imul_nn (4980724590440229601/240000000000000000) (6003832933859930063/288000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1995755/1048576) (2094101/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1997/1024) (49173/1048576) (by norm_num) hx4
  have hc4r : (-827844923/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3263948221/10000000000) := cos_encl2 _ (1997/1024) (isub (-827844923/2000000000) (-3263948221/10000000000) (imul_py (-1851811309/5000000000) (-1849775109/5000000000) pt52.1 hd4.1 (by norm_num)) (imul_px (-435601997/10000000000) (435601997/10000000000) pt52.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1820995739/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1182819431/1250000000) := sin_encl2 _ (1997/1024) (iadd (1820995739/2000000000) (1182819431/1250000000) (imul_nn (9278660179/10000000000) (2322218491/2500000000) pt52.2 hd4.1 (by norm_num)) (imul_nx (-43420371/2500000000) (43420371/2500000000) pt52.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-827844923/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3263948221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1820995739/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1182819431/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1897843483/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1372320713/10000000000) := imul_px (-1897843483/10000000000) (-1372320713/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (239260667/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3389533/7812500) := imul_nn (239260667/625000000) (3389533/7812500) hp4 hs4 (by norm_num)
  have hS4 : (90822777/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1655873231/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-90350147/156250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-135272363/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp79 rp80 h1 h2
  have hx5r : (11564884359440593673/480000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (13940468366138152883/576000000000000000) := imul_nn (11564884359440593673/480000000000000000) (13940468366138152883/576000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (5498681/1048576) (5612743/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (10851/2048) (57031/1048576) (by norm_num) hx5
  have hc5r : (5068577703/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (186971271/312500000) := cos_encl2 _ (10851/2048) (isub (5068577703/10000000000) (186971271/312500000) (imul_nn (2760869793/5000000000) (5529918789/10000000000) pt55.1 hd5.1 (by norm_num)) (imul_nx (-453161883/10000000000) (453161883/10000000000) pt55.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-8632633183/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1603755233/2000000000) := sin_encl2 _ (10851/2048) (iadd (-8632633183/10000000000) (-1603755233/2000000000) (imul_py (-833186643/1000000000) (-4159771459/5000000000) pt55.2 hd5.1 (by norm_num)) (imul_px (-300766753/10000000000) (300766753/10000000000) pt55.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (5068577703/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (186971271/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-8632633183/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1603755233/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1853658353/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (60491503/250000000) := imul_nn (1853658353/10000000000) (60491503/250000000) hp5 hc5 (by norm_num)
  have hi5 : (-3491184457/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1466296099/5000000000) := imul_px (-3491184457/10000000000) (-1466296099/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (2035303907/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4075533351/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1854718773/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3630653907/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp81 rp82 h1 h2
  have hx6r : (38624958878129047397/1440000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (31039365989240705813/1152000000000000000) := imul_nn (38624958878129047397/1440000000000000000) (31039365989240705813/1152000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (1771903/1048576) (1899137/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3585/2048) (63617/1048576) (by norm_num) hx6
  have hc6r : (-2384195369/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29676131/250000000) := cos_encl2 _ (3585/2048) (isub (-2384195369/10000000000) (-29676131/250000000) (imul_py (-1787264963/10000000000) (-891987823/5000000000) pt58.1 hd6.1 (by norm_num)) (imul_px (-298465203/5000000000) (298465203/5000000000) pt58.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (4856223457/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9947421139/10000000000) := sin_encl2 _ (3585/2048) (iadd (4856223457/5000000000) (9947421139/10000000000) (imul_nn (9820880099/10000000000) (4919493977/5000000000) pt58.2 hd6.1 (by norm_num)) (imul_nx (-21686637/2000000000) (21686637/2000000000) pt58.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-2384195369/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-29676131/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (4856223457/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9947421139/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-870225791/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-387366923/10000000000) := imul_px (-870225791/10000000000) (-387366923/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (792362531/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (453848211/1250000000) := imul_nn (792362531/2500000000) (453848211/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (291269529/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (922041607/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-6104143741/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1815261063/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp83 rp84 h1 h2
  have hx7r : (41947985083165248103/1440000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (14045741615066768489/480000000000000000) := imul_nn (41947985083165248103/1440000000000000000) (14045741615066768489/480000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (4191921/1048576) (4329807/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4161/1024) (68943/1048576) (by norm_num) hx7
  have hc7r : (-3283526669/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-22025157/40000000) := cos_encl2 _ (4161/1024) (isub (-3283526669/5000000000) (-22025157/40000000) (imul_py (-1208640483/2000000000) (-6030140173/10000000000) pt61.1 hd7.1 (by norm_num)) (imul_nx (-523850923/10000000000) (523850923/10000000000) pt61.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-836475071/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7552858259/10000000000) := sin_encl2 _ (4161/1024) (iadd (-836475071/1000000000) (-7552858259/10000000000) (imul_py (-995926897/1250000000) (-7950193793/10000000000) pt61.2 hd7.1 (by norm_num)) (imul_nx (-198667767/5000000000) (198667767/5000000000) pt61.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3283526669/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-22025157/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-836475071/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-7552858259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-54946891/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-326364199/2000000000) := imul_px (-54946891/250000000) (-326364199/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (-2799532891/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-27979171/125000000) := imul_px (-2799532891/10000000000) (-27979171/125000000) hp7 hs7 (by norm_num)
  have hS7 : (-258199381/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2056345433/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1112959579/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-2934427903/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp85 rp86 h1 h2
  have hx8r : (44826521313972068857/1440000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (180114988015759530559/5760000000000000000) := imul_nn (44826521313972068857/1440000000000000000) (180114988015759530559/5760000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3143925/524288) (3217675/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (12425/2048) (36875/524288) (by norm_num) hx8
  have hc8r : (1198987847/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9917943461/10000000000) := cos_encl2 _ (12425/2048) (isub (1198987847/1250000000) (9917943461/10000000000) (imul_nn (974284427/1000000000) (9767001967/10000000000) pt64.1 hd8.1 (by norm_num)) (imul_nx (-75470747/5000000000) (75470747/5000000000) pt64.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-113321213/400000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1453827711/10000000000) := sin_encl2 _ (12425/2048) (iadd (-113321213/400000000) (-1453827711/10000000000) (imul_py (-2146083079/10000000000) (-2140774957/10000000000) pt64.2 hd8.1 (by norm_num)) (imul_px (-343473623/5000000000) (343473623/5000000000) pt64.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1198987847/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (9917943461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-113321213/400000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1453827711/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2615009353/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1539585277/5000000000) := imul_nn (2615009353/10000000000) (1539585277/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-175911137/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-198176167/5000000000) := imul_px (-175911137/2000000000) (-198176167/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1582211829/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5135515987/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-9783232317/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-313260407/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp87 rp88 h1 h2
  have hx9r : (11841392553404179297/360000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (190317001215208543487/5760000000000000000) := imul_nn (11841392553404179297/360000000000000000) (190317001215208543487/5760000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (1548565/1048576) (1704683/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (3177/2048) (78059/1048576) (by norm_num) hx9
  have hc9r : (-274786099/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (939542263/10000000000) := cos_encl2 _ (3177/2048) (isub (-274786099/5000000000) (939542263/10000000000) (imul_nn (97357259/5000000000) (195255547/10000000000) pt67.1 hd9.1 (by norm_num)) (imul_px (-186071679/2500000000) (186071679/2500000000) pt67.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (497792739/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2002525793/2000000000) := sin_encl2 _ (3177/2048) (iadd (497792739/500000000) (2002525793/2000000000) (imul_nn (9970390163/10000000000) (4999046791/5000000000) pt67.2 hd9.1 (by norm_num)) (imul_px (-14535383/10000000000) (14535383/10000000000) pt67.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-274786099/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (939542263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (497792739/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2002525793/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-159684783/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (54599051/2000000000) := imul_px (-159684783/10000000000) (54599051/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (252160331/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1454644619/5000000000) := imul_nn (252160331/1000000000) (1454644619/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (711263523/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2704255621/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-7261629007/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1677959451/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-2366223669/10000000000) (-266723821/5000000000) hM hS9 (by norm_num)
  have e2 := imul_px (-109198006893/10000000000) (-25119286031/5000000000) hT hI9 (by norm_num)
  have e3 := icmul (-1437163047/10000000000) (491391459/2000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-113001393609/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (-48315062409/10000000000) := iadd (-113001393609/10000000000) (-48315062409/10000000000) (iadd (-55782115281/5000000000) (-6346502463/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (21295427451/10000000000) (4066571339/500000000) hT hS9 (by norm_num)
  have f2 := imul_nx (314617397/2500000000) (3176962691/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (2269442979/1000000000) (13091801571/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (-4032569191/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (28689263701/5000000000) := isub (-4032569191/5000000000) (28689263701/5000000000) (isub (452961619/250000000) (10009119649/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-4777417/400000000) (69862093/10000000000) hM hr9 (by norm_num)
  have u2 := imul_nn (37748751773/10000000000) (21874471001/5000000000) hT hi9 (by norm_num)
  have hY := iadd (9407329087/2500000000) (8763760819/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-75040239/312500000) (4105213543/10000000000) hT hr9 (by norm_num)
  have v2 := imul_py (-636407021/5000000000) (-945601241/10000000000) hM hi9 (by norm_num)
  have hYI := isub (-1455686407/10000000000) (1075605517/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-141503165709/625000000) (-1121579979263/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (18712673611/10000000000) (9398546007/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (-6180750849/1000000000) (36153443697/10000000000) hw hr9 (by norm_num)
  have g2 := imul_nn (4718593971/10000000000) (10937235501/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-57088914519/10000000000) (23545339599/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-75040239/1250000000) (513151693/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_py (-26347112777/400000000) (-565635957627/10000000000) hw hi9 (by norm_num)
  have hZI := isub (113007127143/2000000000) (659704122811/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-67719698359/5000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (-2667747831/400000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-2761170367/5000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (32107371057/5000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2667747831/400000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_neg (d := (2667747831/400000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 9 σ t (9/16) (5/8) (86617/5760) (4874821/16777216) (2667747831/400000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (86617/5760) ≤ t) (h4 : t ≤ (14501/960)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (86617/5760) ≤ t ∧ t ≤ (14501/960) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp47 rp48 h1 h2
  have hx2r : (3335462741026673091/320000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (5025663632656326917/480000000000000000) := imul_nn (3335462741026673091/320000000000000000) (5025663632656326917/480000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2170623/524288) (2195201/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (8527/2048) (12289/524288) (by norm_num) hx2
  have hc2r : (-2708367969/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2507679673/5000000000) := cos_encl2 _ (8527/2048) (isub (-2708367969/5000000000) (-2507679673/5000000000) (imul_py (-5216764173/10000000000) (-5215331111/10000000000) pt89.1 hd2.1 (by norm_num)) (imul_nx (-39994353/2000000000) (39994353/2000000000) pt89.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-4326856091/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8406812849/10000000000) := sin_encl2 _ (8527/2048) (iadd (-4326856091/5000000000) (-8406812849/10000000000) (imul_py (-8531434321/10000000000) (-852909071/1000000000) pt89.2 hd2.1 (by norm_num)) (imul_nx (-122277861/10000000000) (122277861/10000000000) pt89.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2708367969/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2507679673/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-4326856091/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8406812849/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3830211617/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-679207647/2000000000) := imul_px (-3830211617/10000000000) (-679207647/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-611910001/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1138497001/2000000000) := imul_px (-611910001/1000000000) (-1138497001/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (6169788383/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1320792353/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-611910001/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1138497001/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp50 rp51 h1 h2
  have hx3r : (47579250303742478413/2880000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15930976797989154499/960000000000000000) := imul_nn (47579250303742478413/2880000000000000000) (15930976797989154499/960000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1036523/262144) (1056021/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (4087/1024) (9749/262144) (by norm_num) hx3
  have hc3r : (-6882002331/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1263765837/2000000000) := cos_encl2 _ (4087/1024) (isub (-6882002331/10000000000) (-1263765837/2000000000) (imul_py (-6602698737/10000000000) (-6598132779/10000000000) pt90.1 hd3.1 (by norm_num)) (imul_nx (-139651797/5000000000) (139651797/5000000000) pt90.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-4847397/6250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3629769853/5000000000) := sin_encl2 _ (4087/1024) (iadd (-4847397/6250000) (-3629769853/5000000000) (imul_py (-7510284243/10000000000) (-7505090663/10000000000) pt90.2 hd3.1 (by norm_num)) (imul_nx (-245550957/10000000000) (245550957/10000000000) pt90.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6882002331/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1263765837/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-4847397/6250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3629769853/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1986663529/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-681217511/2000000000) := imul_px (-1986663529/5000000000) (-681217511/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (-4477834847/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-3913166051/10000000000) := imul_px (-4477834847/10000000000) (-3913166051/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (87858453/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (319787421/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-10596934857/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-600353191/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp53 rp54 h1 h2
  have hx4r : (20012776446173464181/960000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1005132726530621539/48000000000000000) := imul_nn (20012776446173464181/960000000000000000) (1005132726530621539/48000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1047047/524288) (1096185/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2093/1024) (24569/524288) (by norm_num) hx4
  have hc4r : (-4974048931/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2067389483/5000000000) := cos_encl2 _ (2093/1024) (isub (-4974048931/10000000000) (-2067389483/5000000000) (imul_py (-4450113/9765625) (-910382437/2000000000) pt91.1 hd4.1 (by norm_num)) (imul_px (-417133219/10000000000) (417133219/10000000000) pt91.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (8678059017/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (227873049/250000000) := sin_encl2 _ (2093/1024) (iadd (8678059017/10000000000) (227873049/250000000) (imul_nn (22229009/25000000) (8901377377/10000000000) pt91.2 hd4.1 (by norm_num)) (imul_nx (-213544583/10000000000) (213544583/10000000000) pt91.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4974048931/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2067389483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (8678059017/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (227873049/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-2487025059/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-189580391/1000000000) := imul_px (-2487025059/10000000000) (-189580391/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (1989453167/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4557462067/10000000000) := imul_nn (1989453167/5000000000) (4557462067/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (-145281867/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (13020703/100000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-6618028523/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5048188989/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp56 rp57 h1 h2
  have hx5r : (46468227887074542013/1920000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2333845916821978999/96000000000000000) := imul_nn (46468227887074542013/1920000000000000000) (2333845916821978999/96000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2806327/524288) (2863561/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5537/1024) (28617/524288) (by norm_num) hx5
  have hc5r : (238951557/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6821887269/10000000000) := cos_encl2 _ (5537/1024) (isub (238951557/400000000) (6821887269/10000000000) (imul_nn (6393069339/10000000000) (1280521371/2000000000) pt92.1 hd5.1 (by norm_num)) (imul_nx (-209640207/5000000000) (209640207/5000000000) pt92.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-8031047921/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7320663407/10000000000) := sin_encl2 _ (5537/1024) (iadd (-8031047921/10000000000) (-7320663407/10000000000) (imul_py (-3840788509/5000000000) (-767013431/1000000000) pt92.2 hd5.1 (by norm_num)) (imul_px (-349470903/10000000000) (349470903/10000000000) pt92.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (238951557/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (6821887269/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-8031047921/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7320663407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1207950299/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (3050841917/10000000000) := imul_nn (1207950299/5000000000) (3050841917/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-359159521/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-592119853/2000000000) := imul_px (-359159521/1000000000) (-592119853/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (66416777/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4352912217/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-10209623733/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-4004394127/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp59 rp60 h1 h2
  have hx6r : (155196829946045539657/5760000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5196460812657786289/192000000000000000) := imul_nn (155196829946045539657/5760000000000000000) (5196460812657786289/192000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (1898971/1048576) (2026021/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3833/2048) (63525/1048576) (by norm_num) hx6
  have hc6r : (-3541329921/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297330971/1250000000) := cos_encl2 _ (3833/2048) (isub (-3541329921/10000000000) (-297330971/1250000000) (imul_py (-740676819/2500000000) (-2957270413/10000000000) pt93.1 hd6.1 (by norm_num)) (imul_px (-115724529/2000000000) (115724529/2000000000) pt93.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9354025711/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4865263619/5000000000) := sin_encl2 _ (3833/2048) (iadd (9354025711/10000000000) (4865263619/5000000000) (imul_nn (9533512921/10000000000) (2387760007/2500000000) pt93.2 hd6.1 (by norm_num)) (imul_nx (-17948721/1000000000) (17948721/1000000000) pt93.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-3541329921/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-297330971/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9354025711/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4865263619/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1445742361/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-868200219/10000000000) := imul_px (-1445742361/10000000000) (-868200219/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3414194941/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (794494483/2000000000) := imul_nn (3414194941/10000000000) (794494483/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (679594503/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1742355999/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-849428599/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-4036315839/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp62 rp63 h1 h2
  have hx7r : (168548899380643145843/5760000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2351470255955334517/80000000000000000) := imul_nn (168548899380643145843/5760000000000000000) (2351470255955334517/80000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (541197/131072) (558451/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (8591/2048) (8627/131072) (by norm_num) hx7
  have hc7r : (-5519635983/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182476761/5000000000) := cos_encl2 _ (8591/2048) (isub (-5519635983/10000000000) (-2182476761/5000000000) (imul_py (-4947653201/10000000000) (-308558519/625000000) pt94.1 hd7.1 (by norm_num)) (imul_nx (-285991391/5000000000) (285991391/5000000000) pt94.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-22539787/25000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-834579413/1000000000) := sin_encl2 _ (8591/2048) (iadd (-22539787/25000000) (-834579413/1000000000) (imul_py (-8690266269/10000000000) (-8671442661/10000000000) pt94.2 hd7.1 (by norm_num)) (imul_nx (-325648531/10000000000) (325648531/10000000000) pt94.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5519635983/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2182476761/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-22539787/25000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-834579413/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1043113547/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-3652177/25000000) := imul_px (-1043113547/5000000000) (-3652177/25000000) hp7 hc7 (by norm_num)
  have hi7 : (-1703848387/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2793185973/10000000000) := imul_px (-1703848387/5000000000) (-2793185973/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (-1406632591/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1011920599/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5101562783/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1707375453/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp65 rp66 h1 h2
  have hx8r : (180114988015601367917/5760000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (30153981795912222227/960000000000000000) := imul_nn (180114988015601367917/5760000000000000000) (30153981795912222227/960000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1608835/262144) (1645693/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (12713/2048) (18429/262144) (by norm_num) hx8
  have hc8r : (2473400881/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2506132551/2500000000) := cos_encl2 _ (12713/2048) (isub (2473400881/2500000000) (2506132551/2500000000) (imul_nn (497337331/500000000) (2492846777/2500000000) pt95.1 hd8.1 (by norm_num)) (imul_nx (-6642887/1250000000) (6642887/1250000000) pt95.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1456934993/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-26534449/5000000000) := sin_encl2 _ (12713/2048) (iadd (-1456934993/10000000000) (-26534449/5000000000) (imul_py (-15118719/200000000) (-754067941/10000000000) pt95.2 hd8.1 (by norm_num)) (imul_px (-700999043/10000000000) (700999043/10000000000) pt95.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (2473400881/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2506132551/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1456934993/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-26534449/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (614322183/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (886052019/2500000000) := imul_nn (614322183/2000000000) (886052019/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-103020903/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-16475999/10000000000) := imul_px (-103020903/2000000000) (-16475999/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (416244581/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2784024637/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-10718230081/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-6845977811/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp68 rp69 h1 h2
  have hx9r : (47579250303762573557/1440000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31861953595965446611/960000000000000000) := imul_nn (47579250303762573557/1440000000000000000) (31861953595965446611/960000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (1703749/1048576) (1859771/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (435/256) (78011/1048576) (by norm_num) hx9
  have hc9r : (-1009270783/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-53930849/1000000000) := cos_encl2 _ (435/256) (isub (-1009270783/5000000000) (-53930849/1000000000) (imul_py (-128069717/1000000000) (-638576443/5000000000) pt96.1 hd9.1 (by norm_num)) (imul_px (-184461099/2500000000) (184461099/2500000000) pt96.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (9794924799/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2002586363/2000000000) := sin_encl2 _ (435/256) (iadd (9794924799/10000000000) (2002586363/2000000000) (imul_nn (4945102469/5000000000) (2479412919/2500000000) pt96.2 hd9.1 (by norm_num)) (imul_nx (-95280139/10000000000) (95280139/10000000000) pt96.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-1009270783/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-53930849/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (9794924799/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2002586363/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-67284751/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-78351189/5000000000) := imul_px (-67284751/1000000000) (-78351189/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1423014883/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (333764553/1000000000) := imul_nn (1423014883/5000000000) (333764553/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (496065407/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (338209181/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1574440063/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3508332281/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-338209181/1250000000) (-434057231/10000000000) hM hS9 (by norm_num)
  have e2 := imul_px (-594556129/50000000) (-52757155761/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-605562759/1000000000) (-705160701/5000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-63836263419/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (-27300767197/5000000000) := iadd (-63836263419/5000000000) (-27300767197/5000000000) (iadd (-7601056203/625000000) (-831112703/156250000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (93245871/62500000) (81739522229/10000000000) hT hS9 (by norm_num)
  have f2 := imul_nx (383723843/2500000000) (1968050079/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (12807133947/5000000000) (3003880977/1000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (-2381946321/1250000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (54590358963/10000000000) := isub (-2381946321/1250000000) (54590358963/10000000000) (isub (5491619601/5000000000) (80204626857/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (6855729/1000000000) (67284751/2000000000) hM hr9 (by norm_num)
  have u2 := imul_nn (10699416677/2500000000) (25207915537/5000000000) hT hi9 (by norm_num)
  have hY := iadd (21433111999/5000000000) (50752254829/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1270437727/1250000000) (-1178219607/5000000000) hT hr9 (by norm_num)
  have v2 := imul_py (-333764553/2000000000) (-622569011/5000000000) hM hi9 (by norm_num)
  have hYI := isub (-4459181897/5000000000) (-687616449/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-456897137587/2000000000) (-2263503776343/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (18881510417/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (8867410609/2500000000) (38427762669/2500000000) hw hr9 (by norm_num)
  have g2 := imul_nn (0) (1260395777/2000000000) hwi hi9 (by norm_num)
  have hZ := iadd (8867410609/2500000000) (160013029561/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1270437727/10000000000) (0) hwi hr9 (by norm_num)
  have g4 := imul_py (-762480344469/10000000000) (-161049978073/2500000000) hw hi9 (by norm_num)
  have hZI := isub (128585894913/2000000000) (762480344469/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-76360115819/5000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (-74553044267/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-6379355827/5000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (1322190881/200000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (74553044267/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_neg (d := (74553044267/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 9 σ t (1/2) (9/16) (14501/960) (699051/2097152) (74553044267/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (86617/5760) ≤ t) (h4 : t ≤ (14501/960)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (86617/5760) ≤ t ∧ t ≤ (14501/960) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp73 rp74 h1 h2
  have hx2r : (3335462741026673091/320000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (5025663632656326917/480000000000000000) := imul_nn (3335462741026673091/320000000000000000) (5025663632656326917/480000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2170623/524288) (2195201/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (8527/2048) (12289/524288) (by norm_num) hx2
  have hc2r : (-2708367969/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2507679673/5000000000) := cos_encl2 _ (8527/2048) (isub (-2708367969/5000000000) (-2507679673/5000000000) (imul_py (-5216764173/10000000000) (-5215331111/10000000000) pt89.1 hd2.1 (by norm_num)) (imul_nx (-39994353/2000000000) (39994353/2000000000) pt89.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-4326856091/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8406812849/10000000000) := sin_encl2 _ (8527/2048) (iadd (-4326856091/5000000000) (-8406812849/10000000000) (imul_py (-8531434321/10000000000) (-852909071/1000000000) pt89.2 hd2.1 (by norm_num)) (imul_nx (-122277861/10000000000) (122277861/10000000000) pt89.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2708367969/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2507679673/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-4326856091/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8406812849/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3667823019/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1626028697/5000000000) := imul_px (-3667823019/10000000000) (-1626028697/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-2929834969/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-5451142381/10000000000) := imul_px (-2929834969/5000000000) (-5451142381/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (6332176981/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3373971303/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-2929834969/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-5451142381/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp75 rp76 h1 h2
  have hx3r : (47579250303742478413/2880000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15930976797989154499/960000000000000000) := imul_nn (47579250303742478413/2880000000000000000) (15930976797989154499/960000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1036523/262144) (1056021/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (4087/1024) (9749/262144) (by norm_num) hx3
  have hc3r : (-6882002331/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1263765837/2000000000) := cos_encl2 _ (4087/1024) (isub (-6882002331/10000000000) (-1263765837/2000000000) (imul_py (-6602698737/10000000000) (-6598132779/10000000000) pt90.1 hd3.1 (by norm_num)) (imul_nx (-139651797/5000000000) (139651797/5000000000) pt90.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-4847397/6250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3629769853/5000000000) := sin_encl2 _ (4087/1024) (iadd (-4847397/6250000) (-3629769853/5000000000) (imul_py (-7510284243/10000000000) (-7505090663/10000000000) pt90.2 hd3.1 (by norm_num)) (imul_nx (-245550957/10000000000) (245550957/10000000000) pt90.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6882002331/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1263765837/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-4847397/6250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3629769853/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-9274153/25000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-636012533/2000000000) := imul_px (-9274153/25000000) (-636012533/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (-4180690377/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-365349189/1000000000) := imul_px (-4180690377/10000000000) (-365349189/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (2622515781/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3567879941/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-2008072063/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-9104634271/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp77 rp78 h1 h2
  have hx4r : (20012776446173464181/960000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1005132726530621539/48000000000000000) := imul_nn (20012776446173464181/960000000000000000) (1005132726530621539/48000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1047047/524288) (1096185/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2093/1024) (24569/524288) (by norm_num) hx4
  have hc4r : (-4974048931/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2067389483/5000000000) := cos_encl2 _ (2093/1024) (isub (-4974048931/10000000000) (-2067389483/5000000000) (imul_py (-4450113/9765625) (-910382437/2000000000) pt91.1 hd4.1 (by norm_num)) (imul_px (-417133219/10000000000) (417133219/10000000000) pt91.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (8678059017/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (227873049/250000000) := sin_encl2 _ (2093/1024) (iadd (8678059017/10000000000) (227873049/250000000) (imul_nn (22229009/25000000) (8901377377/10000000000) pt91.2 hd4.1 (by norm_num)) (imul_nx (-213544583/10000000000) (213544583/10000000000) pt91.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4974048931/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2067389483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (8678059017/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (227873049/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1140306123/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-869229907/5000000000) := imul_px (-1140306123/5000000000) (-869229907/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (3648673119/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (417921153/1000000000) := imul_nn (3648673119/10000000000) (417921153/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (68380707/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1829420127/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1597921799/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4925422741/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp79 rp80 h1 h2
  have hx5r : (46468227887074542013/1920000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2333845916821978999/96000000000000000) := imul_nn (46468227887074542013/1920000000000000000) (2333845916821978999/96000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2806327/524288) (2863561/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5537/1024) (28617/524288) (by norm_num) hx5
  have hc5r : (238951557/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6821887269/10000000000) := cos_encl2 _ (5537/1024) (isub (238951557/400000000) (6821887269/10000000000) (imul_nn (6393069339/10000000000) (1280521371/2000000000) pt92.1 hd5.1 (by norm_num)) (imul_nx (-209640207/5000000000) (209640207/5000000000) pt92.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-8031047921/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7320663407/10000000000) := sin_encl2 _ (5537/1024) (iadd (-8031047921/10000000000) (-7320663407/10000000000) (imul_py (-3840788509/5000000000) (-767013431/1000000000) pt92.2 hd5.1 (by norm_num)) (imul_px (-349470903/10000000000) (349470903/10000000000) pt92.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (238951557/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (6821887269/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-8031047921/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7320663407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (2184708293/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (55177757/200000000) := imul_nn (2184708293/10000000000) (55177757/200000000) hp5 hc5 (by norm_num)
  have hi5 : (-3247893091/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1338640707/5000000000) := imul_px (-3247893091/10000000000) (-1338640707/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (631652957/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4588307977/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-9639580287/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1520540831/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp81 rp82 h1 h2
  have hx6r : (155196829946045539657/5760000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5196460812657786289/192000000000000000) := imul_nn (155196829946045539657/5760000000000000000) (5196460812657786289/192000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (1898971/1048576) (2026021/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3833/2048) (63525/1048576) (by norm_num) hx6
  have hc6r : (-3541329921/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297330971/1250000000) := cos_encl2 _ (3833/2048) (isub (-3541329921/10000000000) (-297330971/1250000000) (imul_py (-740676819/2500000000) (-2957270413/10000000000) pt93.1 hd6.1 (by norm_num)) (imul_px (-115724529/2000000000) (115724529/2000000000) pt93.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9354025711/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4865263619/5000000000) := sin_encl2 _ (3833/2048) (iadd (9354025711/10000000000) (4865263619/5000000000) (imul_nn (9533512921/10000000000) (2387760007/2500000000) pt93.2 hd6.1 (by norm_num)) (imul_nx (-17948721/1000000000) (17948721/1000000000) pt93.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-3541329921/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-297330971/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9354025711/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4865263619/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1292577223/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-776221021/10000000000) := imul_px (-1292577223/10000000000) (-776221021/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3052487001/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (887904979/2500000000) := imul_nn (3052487001/10000000000) (887904979/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (246806921/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (953021739/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3293546643/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-4051084239/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp83 rp84 h1 h2
  have hx7r : (168548899380643145843/5760000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2351470255955334517/80000000000000000) := imul_nn (168548899380643145843/5760000000000000000) (2351470255955334517/80000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (541197/131072) (558451/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (8591/2048) (8627/131072) (by norm_num) hx7
  have hc7r : (-5519635983/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182476761/5000000000) := cos_encl2 _ (8591/2048) (isub (-5519635983/10000000000) (-2182476761/5000000000) (imul_py (-4947653201/10000000000) (-308558519/625000000) pt94.1 hd7.1 (by norm_num)) (imul_nx (-285991391/5000000000) (285991391/5000000000) pt94.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-22539787/25000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-834579413/1000000000) := sin_encl2 _ (8591/2048) (iadd (-22539787/25000000) (-834579413/1000000000) (imul_py (-8690266269/10000000000) (-8671442661/10000000000) pt94.2 hd7.1 (by norm_num)) (imul_nx (-325648531/10000000000) (325648531/10000000000) pt94.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5519635983/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2182476761/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-22539787/25000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-834579413/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-184732373/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1293579483/10000000000) := imul_px (-184732373/1000000000) (-1293579483/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3017465899/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2473324859/10000000000) := imul_px (-3017465899/10000000000) (-2473324859/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (-4906313/80000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2518507473/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1920911837/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-3262204549/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp85 rp86 h1 h2
  have hx8r : (180114988015601367917/5760000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (30153981795912222227/960000000000000000) := imul_nn (180114988015601367917/5760000000000000000) (30153981795912222227/960000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1608835/262144) (1645693/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (12713/2048) (18429/262144) (by norm_num) hx8
  have hc8r : (2473400881/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2506132551/2500000000) := cos_encl2 _ (12713/2048) (isub (2473400881/2500000000) (2506132551/2500000000) (imul_nn (497337331/500000000) (2492846777/2500000000) pt95.1 hd8.1 (by norm_num)) (imul_nx (-6642887/1250000000) (6642887/1250000000) pt95.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1456934993/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-26534449/5000000000) := sin_encl2 _ (12713/2048) (iadd (-1456934993/10000000000) (-26534449/5000000000) (imul_py (-15118719/200000000) (-754067941/10000000000) pt95.2 hd8.1 (by norm_num)) (imul_px (-700999043/10000000000) (700999043/10000000000) pt95.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (2473400881/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2506132551/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1456934993/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-26534449/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2697261049/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (3112261967/10000000000) := imul_nn (2697261049/10000000000) (3112261967/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-45232677/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-14468001/10000000000) := imul_px (-45232677/1000000000) (-14468001/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (520992981/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (35192309/62500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2011377191/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-6538877099/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-246346163/1000000000) (-781489471/10000000000) hM hS8 (by norm_num)
  have e2 := imul_px (-30382271507/2000000000) (-98329499597/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (2697261049/1250000000) (3112261967/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (-132796730773/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (-18553223333/2500000000) := iadd (-132796730773/10000000000) (-18553223333/2500000000) (iadd (-30874963833/2000000000) (-24777747267/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (31338089607/10000000000) (85053945469/10000000000) hT hS8 (by norm_num)
  have f2 := imul_nx (38313733/156250000) (2199943803/5000000000) hM hI8 (by norm_num)
  have f3 := icmul (-45232677/125000000) (-14468001/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (27053946009/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (86220480717/10000000000) := isub (27053946009/10000000000) (86220480717/10000000000) (isub (26938202001/10000000000) (82601866557/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1361614611/10000000000) (-1011472893/10000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-427030631/625000000) (-54391269/2500000000) hT hi8 (by norm_num)
  have hY := iadd (-8194104707/10000000000) (-1229037969/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (20280265649/5000000000) (235056827/50000000) hT hr8 (by norm_num)
  have v2 := imul_nx (10851/20000000) (98946481/5000000000) hM hi8 (by norm_num)
  have hYI := isub (39416639/9765625) (470059399/100000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-456881512587/2000000000) (-2263425651343/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (18797092013/10000000000) (18881510417/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-28438699101/400000000) (-610504984667/10000000000) hw hr8 (by norm_num)
  have g2 := imul_px (-427030631/2500000000) (-13597817/5000000000) hwi hi8 (by norm_num)
  have hZ := iadd (-712675600049/10000000000) (-610532180301/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1267516603/2500000000) (11752841351/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (1637362229/5000000000) (103329869431/10000000000) hw hi8 (by norm_num)
  have hZI := isub (-98259803019/10000000000) (8478116893/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-139605915957/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (-76475551189/10000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (631859111/2500000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (66127475267/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (76475551189/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_neg (d := (76475551189/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (631859111/2500000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (9/16) (5/8) (14501/960) (1302183/4194304) (76475551189/10000000000) (631859111/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (21557/1440) ≤ t) (h4 : t ≤ (86617/5760)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21557/1440) ≤ t ∧ t ≤ (86617/5760) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp97 rp98 h1 h2
  have hx2r : (830120765072814711/80000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (30019164669318879289/2880000000000000000) := imul_nn (830120765072814711/80000000000000000) (30019164669318879289/2880000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4292095/1048576) (4341249/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8431/2048) (24577/1048576) (by norm_num) hx2
  have hc2r : (-5804813001/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-676905343/1250000000) := cos_encl2 _ (8431/2048) (isub (-5804813001/10000000000) (-676905343/1250000000) (imul_py (-2805399231/5000000000) (-5609257283/10000000000) pt46.1 hd2.1 (by norm_num)) (imul_nx (-194014539/10000000000) (194014539/10000000000) pt46.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1681825057/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8143834703/10000000000) := sin_encl2 _ (8431/2048) (iadd (-1681825057/2000000000) (-8143834703/10000000000) (imul_py (-1655523369/2000000000) (-8275343143/10000000000) pt46.2 hd2.1 (by norm_num)) (imul_nx (-3287711/250000000) (3287711/250000000) pt46.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-5804813001/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-676905343/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1681825057/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8143834703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3763956363/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3219921851/10000000000) := imul_px (-3763956363/10000000000) (-3219921851/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-5452644317/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-121058799/250000000) := imul_px (-5452644317/10000000000) (-121058799/250000000) hp2 hs2 (by norm_num)
  have hS2 : (6236043637/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6780078149/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5452644317/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-121058799/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3r : (11841392553399178073/720000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (95158500607642686383/5760000000000000000) := imul_nn (11841392553399178073/720000000000000000) (95158500607642686383/5760000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (4068243/1048576) (4146285/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4011/1024) (39021/1048576) (by norm_num) hx3
  have hc3r : (-1850476997/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6875975519/10000000000) := cos_encl2 _ (4011/1024) (isub (-1850476997/2500000000) (-6875975519/10000000000) (imul_py (-892676771/1250000000) (-7136469339/10000000000) pt49.1 hd3.1 (by norm_num)) (imul_nx (-13024691/500000000) (13024691/500000000) pt49.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-90822129/125000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3364705929/5000000000) := sin_encl2 _ (4011/1024) (iadd (-90822129/125000000) (-3364705929/5000000000) (imul_py (-140000291/200000000) (-1748791907/2500000000) pt49.2 hd3.1 (by norm_num)) (imul_nx (-26575577/1000000000) (26575577/1000000000) pt49.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1850476997/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6875975519/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-90822129/125000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3364705929/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-745028691/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3016429943/10000000000) := imul_px (-745028691/2000000000) (-3016429943/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-3656629723/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-590426751/2000000000) := imul_px (-3656629723/10000000000) (-590426751/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (1255450091/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1881824103/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-227731851/250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-1558897143/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp101 rp102 h1 h2
  have hx4r : (4980724590440229601/240000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (6003832933859930063/288000000000000000) := imul_nn (4980724590440229601/240000000000000000) (6003832933859930063/288000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1995755/1048576) (2094101/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1997/1024) (49173/1048576) (by norm_num) hx4
  have hc4r : (-827844923/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3263948221/10000000000) := cos_encl2 _ (1997/1024) (isub (-827844923/2000000000) (-3263948221/10000000000) (imul_py (-1851811309/5000000000) (-1849775109/5000000000) pt52.1 hd4.1 (by norm_num)) (imul_px (-435601997/10000000000) (435601997/10000000000) pt52.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1820995739/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1182819431/1250000000) := sin_encl2 _ (1997/1024) (iadd (1820995739/2000000000) (1182819431/1250000000) (imul_nn (9278660179/10000000000) (2322218491/2500000000) pt52.2 hd4.1 (by norm_num)) (imul_nx (-43420371/2500000000) (43420371/2500000000) pt52.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-827844923/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3263948221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1820995739/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1182819431/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1740330213/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-576989727/5000000000) := imul_px (-1740330213/10000000000) (-576989727/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (3219094677/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3978515947/10000000000) := imul_nn (3219094677/10000000000) (3978515947/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (770569969/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (163104297/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5890179363/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-476996221/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (11564884359440593673/480000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (13940468366138152883/576000000000000000) := imul_nn (11564884359440593673/480000000000000000) (13940468366138152883/576000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (5498681/1048576) (5612743/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (10851/2048) (57031/1048576) (by norm_num) hx5
  have hc5r : (5068577703/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (186971271/312500000) := cos_encl2 _ (10851/2048) (isub (5068577703/10000000000) (186971271/312500000) (imul_nn (2760869793/5000000000) (5529918789/10000000000) pt55.1 hd5.1 (by norm_num)) (imul_nx (-453161883/10000000000) (453161883/10000000000) pt55.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-8632633183/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1603755233/2000000000) := sin_encl2 _ (10851/2048) (iadd (-8632633183/10000000000) (-1603755233/2000000000) (imul_py (-833186643/1000000000) (-4159771459/5000000000) pt55.2 hd5.1 (by norm_num)) (imul_px (-300766753/10000000000) (300766753/10000000000) pt55.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (5068577703/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (186971271/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-8632633183/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1603755233/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (757928711/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (437621643/2000000000) := imul_nn (757928711/5000000000) (437621643/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-315709191/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2398172047/10000000000) := imul_px (-315709191/1000000000) (-2398172047/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2286427391/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4797776967/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-9047271273/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1242828363/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp105 rp106 h1 h2
  have hx6r : (38624958878129047397/1440000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (31039365989240705813/1152000000000000000) := imul_nn (38624958878129047397/1440000000000000000) (31039365989240705813/1152000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (1771903/1048576) (1899137/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3585/2048) (63617/1048576) (by norm_num) hx6
  have hc6r : (-2384195369/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29676131/250000000) := cos_encl2 _ (3585/2048) (isub (-2384195369/10000000000) (-29676131/250000000) (imul_py (-1787264963/10000000000) (-891987823/5000000000) pt58.1 hd6.1 (by norm_num)) (imul_px (-298465203/5000000000) (298465203/5000000000) pt58.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (4856223457/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9947421139/10000000000) := sin_encl2 _ (3585/2048) (iadd (4856223457/5000000000) (9947421139/10000000000) (imul_nn (9820880099/10000000000) (4919493977/5000000000) pt58.2 hd6.1 (by norm_num)) (imul_nx (-21686637/2000000000) (21686637/2000000000) pt58.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-2384195369/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-29676131/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (4856223457/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9947421139/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-389016037/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-30963751/1000000000) := imul_px (-389016037/5000000000) (-30963751/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (2533465267/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1623065961/5000000000) := imul_nn (2533465267/10000000000) (1623065961/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1508395317/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4488139457/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3256903003/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2968009893/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp107 rp108 h1 h2
  have hx7r : (41947985083165248103/1440000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (14045741615066768489/480000000000000000) := imul_nn (41947985083165248103/1440000000000000000) (14045741615066768489/480000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (4191921/1048576) (4329807/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4161/1024) (68943/1048576) (by norm_num) hx7
  have hc7r : (-3283526669/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-22025157/40000000) := cos_encl2 _ (4161/1024) (isub (-3283526669/5000000000) (-22025157/40000000) (imul_py (-1208640483/2000000000) (-6030140173/10000000000) pt61.1 hd7.1 (by norm_num)) (imul_nx (-523850923/10000000000) (523850923/10000000000) pt61.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-836475071/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7552858259/10000000000) := sin_encl2 _ (4161/1024) (iadd (-836475071/1000000000) (-7552858259/10000000000) (imul_py (-995926897/1250000000) (-7950193793/10000000000) pt61.2 hd7.1 (by norm_num)) (imul_nx (-198667767/5000000000) (198667767/5000000000) pt61.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3283526669/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-22025157/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-836475071/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-7552858259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1946186589/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-25589701/200000000) := imul_px (-1946186589/10000000000) (-25589701/200000000) hp7 hc7 (by norm_num)
  have hi7 : (-1239472623/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-87752103/500000000) := imul_px (-1239472623/5000000000) (-87752103/500000000) hp7 hs7 (by norm_num)
  have hS7 : (-54723909/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3208654407/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-2248187813/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-4723051953/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp109 rp110 h1 h2
  have hx8r : (44826521313972068857/1440000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (180114988015759530559/5760000000000000000) := imul_nn (44826521313972068857/1440000000000000000) (180114988015759530559/5760000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3143925/524288) (3217675/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (12425/2048) (36875/524288) (by norm_num) hx8
  have hc8r : (1198987847/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9917943461/10000000000) := cos_encl2 _ (12425/2048) (isub (1198987847/1250000000) (9917943461/10000000000) (imul_nn (974284427/1000000000) (9767001967/10000000000) pt64.1 hd8.1 (by norm_num)) (imul_nx (-75470747/5000000000) (75470747/5000000000) pt64.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-113321213/400000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1453827711/10000000000) := sin_encl2 _ (12425/2048) (iadd (-113321213/400000000) (-1453827711/10000000000) (imul_py (-2146083079/10000000000) (-2140774957/10000000000) pt64.2 hd8.1 (by norm_num)) (imul_px (-343473623/5000000000) (343473623/5000000000) pt64.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1198987847/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (9917943461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-113321213/400000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1453827711/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (504111977/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (675974931/2500000000) := imul_nn (504111977/2500000000) (675974931/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-772360717/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-305629437/10000000000) := imul_px (-772360717/10000000000) (-305629437/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (394664159/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5912554131/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-9765111969/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-502868139/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp111 rp112 h1 h2
  have hx9r : (11841392553404179297/360000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (190317001215208543487/5760000000000000000) := imul_nn (11841392553404179297/360000000000000000) (190317001215208543487/5760000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (1548565/1048576) (1704683/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (3177/2048) (78059/1048576) (by norm_num) hx9
  have hc9r : (-274786099/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (939542263/10000000000) := cos_encl2 _ (3177/2048) (isub (-274786099/5000000000) (939542263/10000000000) (imul_nn (97357259/5000000000) (195255547/10000000000) pt67.1 hd9.1 (by norm_num)) (imul_px (-186071679/2500000000) (186071679/2500000000) pt67.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (497792739/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2002525793/2000000000) := sin_encl2 _ (3177/2048) (iadd (497792739/500000000) (2002525793/2000000000) (imul_nn (9970390163/10000000000) (4999046791/5000000000) pt67.2 hd9.1 (by norm_num)) (imul_px (-14535383/10000000000) (14535383/10000000000) pt67.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-274786099/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (939542263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (497792739/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2002525793/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2783899/200000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (118983037/5000000000) := imul_px (-2783899/200000000) (118983037/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (239500441/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (633996493/2500000000) := imul_nn (239500441/1250000000) (633996493/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (719730843/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1230104041/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-7849108441/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1246347709/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp113 rp114 h1 h2
  have hx10r : (4963682684965247227/144000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (33240502166657090791/960000000000000000) := imul_nn (4963682684965247227/144000000000000000) (33240502166657090791/960000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (3202423/1048576) (3365513/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (3207/1024) (81545/1048576) (by norm_num) hx10
  have hc10r : (-10007111459/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-311303101/312500000) := cos_encl2 _ (3207/1024) (isub (-10007111459/10000000000) (-311303101/312500000) (imul_py (-9999524037/10000000000) (-4984643327/5000000000) pt70.1 hd10.1 (by norm_num)) (imul_px (-3793711/5000000000) (3793711/5000000000) pt70.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-340183061/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10940029/125000000) := sin_encl2 _ (3207/1024) (iadd (-340183061/5000000000) (10940029/125000000) (imul_nn (19454117/2000000000) (97565613/10000000000) pt70.2 hd10.1 (by norm_num)) (imul_nx (-777636707/10000000000) (777636707/10000000000) pt70.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-10007111459/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-311303101/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-340183061/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (10940029/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-2373061359/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-885733407/5000000000) := imul_px (-2373061359/10000000000) (-885733407/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-161340319/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (25942911/1250000000) := imul_px (-161340319/10000000000) (25942911/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (-933599673/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4379053391/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-200261219/250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-228515213/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_nx (-821072511/5000000000) (175049939/5000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-30114628483/2500000000) (-1069032649/312500000) hT hI10 (by norm_num)
  have e3 := icmul (-2373061359/1000000000) (-885733407/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-4557227267/312500000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (-5157361303/1000000000) := iadd (-4557227267/312500000) (-5157361303/1000000000) (iadd (-61050329477/5000000000) (-3385894489/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-14039167167/10000000000) (3292538781/500000000) hT hS10 (by norm_num)
  have f2 := imul_nx (17852751/312500000) (600783657/2000000000) hM hI10 (by norm_num)
  have f3 := icmul (-161340319/1000000000) (25942911/125000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (-4779629583/2500000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (33446445389/5000000000) := isub (-4779629583/2500000000) (33446445389/5000000000) (isub (-4260771363/2500000000) (16319871897/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (442866703/10000000000) (88989801/1000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-1213091529/5000000000) (1560484113/5000000000) hT hi10 (by norm_num)
  have hY := iadd (-396663271/2000000000) (1002716559/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-557583159/156250000) (-13259552121/5000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (-77828733/10000000000) (3025131/500000000) hM hi10 (by norm_num)
  have hYI := isub (-8936456199/2500000000) (-26441275509/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-283016097043/1250000000) (-1121306541763/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (18712673611/5000000000) (9398546007/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (39727146541/1000000000) (107458330219/2000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-1213091529/10000000000) (1560484113/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (396058373881/10000000000) (67356516901/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-557583159/312500000) (-331488803/500000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (-4699047307/1000000000) (2283095369/625000000) hw hi10 (by norm_num)
  have hZI := isub (-3398261687/625000000) (4036069701/1000000000) g3 g4 (by norm_num)
  have hPR2 : (-144536219213/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (-46091520391/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-6350982137/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (42551071159/5000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (46091520391/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_neg (d := (46091520391/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 10 σ t (5/8) (3/4) (86617/5760) (3978507/16777216) (46091520391/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

end RB2_H1_c4
end EM

#print axioms EM.RB2_H1_c4.tile0
#print axioms EM.RB2_H1_c4.tile1
#print axioms EM.RB2_H1_c4.tile2
#print axioms EM.RB2_H1_c4.tile3
#print axioms EM.RB2_H1_c4.tile4
#print axioms EM.RB2_H1_c4.tile5
#print axioms EM.RB2_H1_c4.tile6
#print axioms EM.RB2_H1_c4.tile7
