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
namespace RB2_H1_c5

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

theorem pt0 : ((-5216764173/10000000000) ≤ Real.cos (8527/2048) ∧ Real.cos (8527/2048) ≤ (-1304191043/2500000000)) ∧ ((-8531434321/10000000000) ≤ Real.sin (8527/2048) ∧ Real.sin (8527/2048) ≤ (-106642929/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 6 8 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 5 8 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-6602698737/10000000000) ≤ Real.cos (4087/1024) ∧ Real.cos (4087/1024) ≤ (-412668671/625000000)) ∧ ((-7510284243/10000000000) ≤ Real.sin (4087/1024) ∧ Real.sin (4087/1024) ≤ (-3755142121/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 6 8 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 5 8 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-4450113/9765625) ≤ Real.cos (2093/1024) ∧ Real.cos (2093/1024) ≤ (-4556915711/10000000000)) ∧ ((278168043/312500000) ≤ Real.sin (2093/1024) ∧ Real.sin (2093/1024) ≤ (8901377377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 6 8 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 5 8 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((3201303427/5000000000) ≤ Real.cos (5537/1024) ∧ Real.cos (5537/1024) ≤ (1280521371/2000000000)) ∧ ((-3840788509/5000000000) ≤ Real.sin (5537/1024) ∧ Real.sin (5537/1024) ≤ (-7681577017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 6 8 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 5 8 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-740676819/2500000000) ≤ Real.cos (3833/2048) ∧ Real.cos (3833/2048) ≤ (-118508291/400000000)) ∧ ((9551040027/10000000000) ≤ Real.sin (3833/2048) ∧ Real.sin (3833/2048) ≤ (2387760007/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 6 8 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 5 8 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4947653201/10000000000) ≤ Real.cos (8591/2048) ∧ Real.cos (8591/2048) ≤ (-12369133/25000000)) ∧ ((-8690266269/10000000000) ≤ Real.sin (8591/2048) ∧ Real.sin (8591/2048) ≤ (-2172566567/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 6 8 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 5 8 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((9971387107/10000000000) ≤ Real.cos (12713/2048) ∧ Real.cos (12713/2048) ≤ (2492846777/2500000000)) ∧ ((-15118719/200000000) ≤ Real.sin (12713/2048) ∧ Real.sin (12713/2048) ≤ (-755935949/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 6 8 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 5 8 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-128069717/1000000000) ≤ Real.cos (435/256) ∧ Real.cos (435/256) ≤ (-1280697169/10000000000)) ∧ ((396706067/400000000) ≤ Real.sin (435/256) ∧ Real.sin (435/256) ≤ (2479412919/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 6 8 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 5 8 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-2405634683/5000000000) ≤ Real.cos (8623/2048) ∧ Real.cos (8623/2048) ≤ (-962253873/2000000000)) ∧ ((-4383254701/5000000000) ≤ Real.sin (8623/2048) ∧ Real.sin (8623/2048) ≤ (-8766509401/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 9 16 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 8 16 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-6027629541/10000000000) ≤ Real.cos (4163/1024) ∧ Real.cos (4163/1024) ≤ (-301381477/500000000)) ∧ ((-7979203101/10000000000) ≤ Real.sin (4163/1024) ∧ Real.sin (4163/1024) ≤ (-79792031/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 9 16 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 8 16 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-2685093557/5000000000) ≤ Real.cos (2189/1024) ∧ Real.cos (2189/1024) ≤ (-5370187113/10000000000)) ∧ ((8435703311/10000000000) ≤ Real.sin (2189/1024) ∧ Real.sin (2189/1024) ≤ (527231457/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 9 16 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 8 16 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((57568551/80000000) ≤ Real.cos (353/64) ∧ Real.cos (353/64) ≤ (1799017219/2500000000)) ∧ ((-867977109/1250000000) ≤ Real.sin (353/64) ∧ Real.sin (353/64) ≤ (-6943816871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 9 16 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 8 16 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-409475841/1000000000) ≤ Real.cos (4081/2048) ∧ Real.cos (4081/2048) ≤ (-4094758409/10000000000)) ∧ ((1140401201/1250000000) ≤ Real.sin (4081/2048) ∧ Real.sin (4081/2048) ≤ (9123209609/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 9 16 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 8 16 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-3766868697/10000000000) ≤ Real.cos (2215/512) ∧ Real.cos (2215/512) ≤ (-470858587/1250000000)) ∧ ((-9263406513/10000000000) ≤ Real.sin (2215/512) ∧ Real.sin (2215/512) ≤ (-578962907/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 9 16 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 8 16 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1995844937/2000000000) ≤ Real.cos (1625/256) ∧ Real.cos (1625/256) ≤ (4989612343/5000000000)) ∧ ((322131449/5000000000) ≤ Real.sin (1625/256) ∧ Real.sin (1625/256) ≤ (644262899/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 9 16 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 8 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-341670629/1250000000) ≤ Real.cos (473/256) ∧ Real.cos (473/256) ≤ (-2733365031/10000000000)) ∧ ((75149881/78125000) ≤ Real.sin (473/256) ∧ Real.sin (473/256) ≤ (9619184769/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 9 16 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 8 16 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 10 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 9 16 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt62 : ((-2197602429/5000000000) ≤ Real.cos (8719/2048) ∧ Real.cos (8719/2048) ≤ (-4395204857/10000000000)) ∧ ((-449116283/500000000) ≤ Real.sin (8719/2048) ∧ Real.sin (8719/2048) ≤ (-8982325659/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp63 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 5 8 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 4 8 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt65 : ((-1354843213/2500000000) ≤ Real.cos (4239/1024) ∧ Real.cos (4239/1024) ≤ (-5419372851/10000000000)) ∧ ((-8404189307/10000000000) ≤ Real.sin (4239/1024) ∧ Real.sin (4239/1024) ≤ (-4202094653/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp66 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 5 8 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 4 8 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt68 : ((-3066218997/5000000000) ≤ Real.cos (4569/2048) ∧ Real.cos (4569/2048) ≤ (-6132437993/10000000000)) ∧ ((3949468453/5000000000) ≤ Real.sin (4569/2048) ∧ Real.sin (4569/2048) ≤ (7898936907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp69 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 5 8 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 4 8 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((988505977/1250000000) ≤ Real.cos (11519/2048) ∧ Real.cos (11519/2048) ≤ (7908047817/10000000000)) ∧ ((-6120684581/10000000000) ≤ Real.sin (11519/2048) ∧ Real.sin (11519/2048) ≤ (-306034229/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 5 8 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 4 8 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((-1291709647/2500000000) ≤ Real.cos (4329/2048) ∧ Real.cos (4329/2048) ≤ (-5166838587/10000000000)) ∧ ((8561762611/10000000000) ≤ Real.sin (4329/2048) ∧ Real.sin (4329/2048) ≤ (2140440653/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 5 8 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 4 8 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((-2521190773/10000000000) ≤ Real.cos (9129/2048) ∧ Real.cos (9129/2048) ≤ (-630297693/2500000000)) ∧ ((-9676962183/10000000000) ≤ Real.sin (9129/2048) ∧ Real.sin (9129/2048) ≤ (-4838481091/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 5 8 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 4 8 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((4895225389/5000000000) ≤ Real.cos (105/512) ∧ Real.cos (105/512) ≤ (9790450779/10000000000)) ∧ ((509109121/2500000000) ≤ Real.sin (105/512) ∧ Real.sin (105/512) ≤ (407287297/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 5 8 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 4 8 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((-1031479319/2500000000) ≤ Real.cos (511/256) ∧ Real.cos (511/256) ≤ (-165036691/400000000)) ∧ ((2277290147/2500000000) ≤ Real.sin (511/256) ∧ Real.sin (511/256) ≤ (9109160589/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 5 8 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 4 8 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((-8975779551/10000000000) ≤ Real.cos (7369/2048) ∧ Real.cos (7369/2048) ≤ (-179515591/200000000)) ∧ ((-4408557753/10000000000) ≤ Real.sin (7369/2048) ∧ Real.sin (7369/2048) ≤ (-551069719/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 5 8 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 4 8 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((164603001/500000000) ≤ Real.cos (5169/1024) ∧ Real.cos (5169/1024) ≤ (3292060021/10000000000)) ∧ ((-9442581259/10000000000) ≤ Real.sin (5169/1024) ∧ Real.sin (5169/1024) ≤ (-4721290629/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 5 8 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 4 8 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((9961401047/10000000000) ≤ Real.cos (45/512) ∧ Real.cos (45/512) ≤ (1245175131/1250000000)) ∧ ((87777513/1000000000) ≤ Real.sin (45/512) ∧ Real.sin (45/512) ≤ (877775131/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 5 8 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 4 8 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((-2302250859/5000000000) ≤ Real.cos (8671/2048) ∧ Real.cos (8671/2048) ≤ (-4604501717/10000000000)) ∧ ((-8876855521/10000000000) ≤ Real.sin (8671/2048) ∧ Real.sin (8671/2048) ≤ (-55480347/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-715930549/1250000000) ≤ Real.cos (4201/1024) ∧ Real.cos (4201/1024) ≤ (-5727444391/10000000000)) ∧ ((-4098669929/5000000000) ≤ Real.sin (4201/1024) ∧ Real.sin (4201/1024) ≤ (-8197339857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-575956713/1000000000) ≤ Real.cos (2237/1024) ∧ Real.cos (2237/1024) ≤ (-5759567129/10000000000)) ∧ ((4087400961/5000000000) ≤ Real.sin (2237/1024) ∧ Real.sin (2237/1024) ≤ (8174801923/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((1512333451/2000000000) ≤ Real.cos (11407/2048) ∧ Real.cos (11407/2048) ≤ (945208407/1250000000)) ∧ ((-6543790057/10000000000) ≤ Real.sin (11407/2048) ∧ Real.sin (11407/2048) ≤ (-817973757/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-4639299561/10000000000) ≤ Real.cos (4205/2048) ∧ Real.cos (4205/2048) ≤ (-115982489/250000000)) ∧ ((1771743769/2000000000) ≤ Real.sin (4205/2048) ∧ Real.sin (4205/2048) ≤ (4429359423/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-3148504977/10000000000) ≤ Real.cos (8995/2048) ∧ Real.cos (8995/2048) ≤ (-196781561/625000000)) ∧ ((-9491412773/10000000000) ≤ Real.sin (8995/2048) ∧ Real.sin (8995/2048) ≤ (-2372853193/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((309665767/312500000) ≤ Real.cos (1643/256) ∧ Real.cos (1643/256) ≤ (1981860909/2000000000)) ∧ ((134375721/1000000000) ≤ Real.sin (1643/256) ∧ Real.sin (1643/256) ≤ (1343757211/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-85977721/250000000) ≤ Real.cos (123/64) ∧ Real.cos (123/64) ≤ (-3439108839/10000000000)) ∧ ((9390022917/10000000000) ≤ Real.sin (123/64) ∧ Real.sin (123/64) ≤ (4695011459/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-9290664789/10000000000) ≤ Real.cos (3605/1024) ∧ Real.cos (3605/1024) ≤ (-2322666197/2500000000)) ∧ ((-1849563989/5000000000) ≤ Real.sin (3605/1024) ∧ Real.sin (3605/1024) ≤ (-3699127977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp104 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 6 8 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 5 8 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt106 : ((1258362029/5000000000) ≤ Real.cos (2543/512) ∧ Real.cos (2543/512) ≤ (2516724059/10000000000)) ∧ ((-483906241/500000000) ≤ Real.sin (2543/512) ∧ Real.sin (2543/512) ≤ (-9678124819/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp107 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 11 (by norm_num) (3/4) 6 8 (1388817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 5 8 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt109 : ((156248797/156250000) ≤ Real.cos (3219/512) ∧ Real.cos (3219/512) ≤ (9999923009/10000000000)) ∧ ((39240577/10000000000) ≤ Real.sin (3219/512) ∧ Real.sin (3219/512) ≤ (19620289/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp110 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 12 (by norm_num) (3/4) 6 8 (2602157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 5 8 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt112 : ((-2707634299/5000000000) ≤ Real.cos (8479/2048) ∧ Real.cos (8479/2048) ≤ (-5415268597/10000000000)) ∧ ((-8406834483/10000000000) ≤ Real.sin (8479/2048) ∧ Real.sin (8479/2048) ≤ (-4203417241/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp113 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 7 8 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 6 8 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt115 : ((-6876790943/10000000000) ≤ Real.cos (4049/1024) ∧ Real.cos (4049/1024) ≤ (-3438395471/5000000000)) ∧ ((-3630073909/5000000000) ≤ Real.sin (4049/1024) ∧ Real.sin (4049/1024) ≤ (-7260147817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp116 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 7 8 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 6 8 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt118 : ((-1033702743/2500000000) ≤ Real.cos (2045/1024) ∧ Real.cos (2045/1024) ≤ (-4134810971/10000000000)) ∧ ((9105127029/10000000000) ≤ Real.sin (2045/1024) ∧ Real.sin (2045/1024) ≤ (910512703/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp119 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 7 8 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 6 8 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt121 : ((1493289537/2500000000) ≤ Real.cos (5481/1024) ∧ Real.cos (5481/1024) ≤ (5973158149/10000000000)) ∧ ((-1604012241/2000000000) ≤ Real.sin (5481/1024) ∧ Real.sin (5481/1024) ≤ (-2005015301/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp122 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 7 8 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 6 8 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt124 : ((-1189673019/5000000000) ≤ Real.cos (3709/2048) ∧ Real.cos (3709/2048) ≤ (-2379346037/10000000000)) ∧ ((9712811767/10000000000) ≤ Real.sin (3709/2048) ∧ Real.sin (3709/2048) ≤ (1214101471/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp125 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 7 8 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 6 8 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt127 : ((-550526221/1000000000) ≤ Real.cos (8457/2048) ∧ Real.cos (8457/2048) ≤ (-5505262209/10000000000)) ∧ ((-333927149/400000000) ≤ Real.sin (8457/2048) ∧ Real.sin (8457/2048) ≤ (-2087044681/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp128 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (7/8) 7 8 (1528371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((7:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (974623/4194304) :=
  rpow_hi 7 (by norm_num) (3/4) 6 8 (974623/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt130 : ((9893640789/10000000000) ≤ Real.cos (12569/2048) ∧ Real.cos (12569/2048) ≤ (989364079/1000000000)) ∧ ((-1454603703/10000000000) ≤ Real.sin (12569/2048) ∧ Real.sin (12569/2048) ≤ (-727301851/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp131 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (7/8) 7 8 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((8:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 8 (by norm_num) (3/4) 6 8 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 8 8 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 7 8 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 8 8 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((3:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (6415625/16777216) :=
  rpow_hi 3 (by norm_num) (7/8) 7 8 (6415625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 8 8 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((4:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (4987899/16777216) :=
  rpow_hi 4 (by norm_num) (7/8) 7 8 (4987899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 8 8 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((5:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1025797/4194304) :=
  rpow_hi 5 (by norm_num) (7/8) 7 8 (1025797/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 8 8 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((6:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3498145/16777216) :=
  rpow_hi 6 (by norm_num) (7/8) 7 8 (3498145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (86617/5760) ≤ t) (h4 : t ≤ (14501/960)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (86617/5760) ≤ t ∧ t ≤ (14501/960) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (3335462741026673091/320000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (5025663632656326917/480000000000000000) := imul_nn (3335462741026673091/320000000000000000) (5025663632656326917/480000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2170623/524288) (2195201/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (8527/2048) (12289/524288) (by norm_num) hx2
  have hc2r : (-2708367969/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2507679673/5000000000) := cos_encl2 _ (8527/2048) (isub (-2708367969/5000000000) (-2507679673/5000000000) (imul_py (-5216764173/10000000000) (-5215331111/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-39994353/2000000000) (39994353/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-4326856091/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8406812849/10000000000) := sin_encl2 _ (8527/2048) (iadd (-4326856091/5000000000) (-8406812849/10000000000) (imul_py (-8531434321/10000000000) (-852909071/1000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-122277861/10000000000) (122277861/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2708367969/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2507679673/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-4326856091/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8406812849/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1756159733/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-372768727/1250000000) := imul_px (-1756159733/5000000000) (-372768727/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-1402809833/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-999743933/2000000000) := imul_px (-1402809833/2500000000) (-999743933/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3243840267/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (877231273/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1402809833/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-999743933/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (47579250303742478413/2880000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15930976797989154499/960000000000000000) := imul_nn (47579250303742478413/2880000000000000000) (15930976797989154499/960000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1036523/262144) (1056021/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (4087/1024) (9749/262144) (by norm_num) hx3
  have hc3r : (-6882002331/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1263765837/2000000000) := cos_encl2 _ (4087/1024) (isub (-6882002331/10000000000) (-1263765837/2000000000) (imul_py (-6602698737/10000000000) (-6598132779/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-139651797/5000000000) (139651797/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-4847397/6250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3629769853/5000000000) := sin_encl2 _ (4087/1024) (iadd (-4847397/6250000) (-3629769853/5000000000) (imul_py (-7510284243/10000000000) (-7505090663/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-245550957/10000000000) (245550957/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6882002331/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1263765837/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-4847397/6250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3629769853/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3463491573/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-11088059/40000000) := imul_px (-3463491573/10000000000) (-11088059/40000000) hp3 hc3 (by norm_num)
  have hi3 : (-3903263697/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-199043511/625000000) := imul_px (-3903263697/10000000000) (-199043511/625000000) hp3 hs3 (by norm_num)
  have hS3 : (3024188961/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2122917717/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-9514503029/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-8183415841/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (20012776446173464181/960000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1005132726530621539/48000000000000000) := imul_nn (20012776446173464181/960000000000000000) (1005132726530621539/48000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1047047/524288) (1096185/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (2093/1024) (24569/524288) (by norm_num) hx4
  have hc4r : (-4974048931/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2067389483/5000000000) := cos_encl2 _ (2093/1024) (isub (-4974048931/10000000000) (-2067389483/5000000000) (imul_py (-4450113/9765625) (-910382437/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-417133219/10000000000) (417133219/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (8678059017/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (227873049/250000000) := sin_encl2 _ (2093/1024) (iadd (8678059017/10000000000) (227873049/250000000) (imul_nn (22229009/25000000) (8901377377/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-213544583/10000000000) (213544583/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4974048931/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2067389483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (8678059017/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (227873049/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-209133073/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1461864481/10000000000) := imul_px (-209133073/1000000000) (-1461864481/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (3068155843/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (119761063/312500000) := imul_nn (3068155843/10000000000) (119761063/312500000) hp4 hs4 (by norm_num)
  have hS4 : (932858231/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2783970953/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3223173593/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-174042473/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (46468227887074542013/1920000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2333845916821978999/96000000000000000) := imul_nn (46468227887074542013/1920000000000000000) (2333845916821978999/96000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2806327/524288) (2863561/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5537/1024) (28617/524288) (by norm_num) hx5
  have hc5r : (238951557/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6821887269/10000000000) := cos_encl2 _ (5537/1024) (isub (238951557/400000000) (6821887269/10000000000) (imul_nn (6393069339/10000000000) (1280521371/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-209640207/5000000000) (209640207/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-8031047921/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7320663407/10000000000) := sin_encl2 _ (5537/1024) (iadd (-8031047921/10000000000) (-7320663407/10000000000) (imul_py (-3840788509/5000000000) (-767013431/1000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-349470903/10000000000) (349470903/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (238951557/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (6821887269/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-8031047921/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7320663407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (357315713/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (311859149/1250000000) := imul_nn (357315713/2000000000) (311859149/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-1468541283/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-437877551/2000000000) := imul_px (-1468541283/5000000000) (-437877551/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (679859199/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1055768829/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1172928719/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-327022479/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (155196829946045539657/5760000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5196460812657786289/192000000000000000) := imul_nn (155196829946045539657/5760000000000000000) (5196460812657786289/192000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (1898971/1048576) (2026021/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3833/2048) (63525/1048576) (by norm_num) hx6
  have hc6r : (-3541329921/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297330971/1250000000) := cos_encl2 _ (3833/2048) (isub (-3541329921/10000000000) (-297330971/1250000000) (imul_py (-740676819/2500000000) (-2957270413/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-115724529/2000000000) (115724529/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (9354025711/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4865263619/5000000000) := sin_encl2 _ (3833/2048) (iadd (9354025711/10000000000) (4865263619/5000000000) (imul_nn (9533512921/10000000000) (2387760007/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-17948721/1000000000) (17948721/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-3541329921/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-297330971/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (9354025711/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4865263619/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1155638627/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-620463777/10000000000) := imul_px (-1155638627/10000000000) (-620463777/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1219986037/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1587676577/5000000000) := imul_nn (1219986037/5000000000) (1587676577/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1563798169/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (291148773/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3471728839/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1682548213/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (168548899380643145843/5760000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2351470255955334517/80000000000000000) := imul_nn (168548899380643145843/5760000000000000000) (2351470255955334517/80000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (541197/131072) (558451/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (8591/2048) (8627/131072) (by norm_num) hx7
  have hc7r : (-5519635983/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182476761/5000000000) := cos_encl2 _ (8591/2048) (isub (-5519635983/10000000000) (-2182476761/5000000000) (imul_py (-4947653201/10000000000) (-308558519/625000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-285991391/5000000000) (285991391/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-22539787/25000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-834579413/1000000000) := sin_encl2 _ (8591/2048) (iadd (-22539787/25000000) (-834579413/1000000000) (imul_py (-8690266269/10000000000) (-8671442661/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-325648531/10000000000) (325648531/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5519635983/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2182476761/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-22539787/25000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-834579413/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1635778023/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-507137613/5000000000) := imul_px (-1635778023/10000000000) (-507137613/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-2671921723/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1939294929/10000000000) := imul_px (-2671921723/10000000000) (-1939294929/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (-35989927/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1822052571/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-9615379401/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1060878271/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (180114988015601367917/5760000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (30153981795912222227/960000000000000000) := imul_nn (180114988015601367917/5760000000000000000) (30153981795912222227/960000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1608835/262144) (1645693/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (12713/2048) (18429/262144) (by norm_num) hx8
  have hc8r : (2473400881/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2506132551/2500000000) := cos_encl2 _ (12713/2048) (isub (2473400881/2500000000) (2506132551/2500000000) (imul_nn (497337331/500000000) (2492846777/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-6642887/1250000000) (6642887/1250000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1456934993/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-26534449/5000000000) := sin_encl2 _ (12713/2048) (iadd (-1456934993/10000000000) (-26534449/5000000000) (imul_py (-15118719/200000000) (-754067941/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-700999043/10000000000) (700999043/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (2473400881/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2506132551/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1456934993/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-26534449/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1039936319/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1366479077/5000000000) := imul_nn (1039936319/5000000000) (1366479077/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-198599949/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-5578177/5000000000) := imul_px (-198599949/5000000000) (-5578177/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (125493299/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (49820807/78125000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-10012579299/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-5315547709/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (47579250303762573557/1440000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31861953595965446611/960000000000000000) := imul_nn (47579250303762573557/1440000000000000000) (31861953595965446611/960000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (1703749/1048576) (1859771/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (435/256) (78011/1048576) (by norm_num) hx9
  have hc9r : (-1009270783/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-53930849/1000000000) := cos_encl2 _ (435/256) (isub (-1009270783/5000000000) (-53930849/1000000000) (imul_py (-128069717/1000000000) (-638576443/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-184461099/2500000000) (184461099/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (9794924799/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2002586363/2000000000) := sin_encl2 _ (435/256) (iadd (9794924799/10000000000) (2002586363/2000000000) (imul_nn (4945102469/5000000000) (2479412919/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-95280139/10000000000) (95280139/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-1009270783/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-53930849/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (9794924799/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2002586363/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-511253649/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-103789879/10000000000) := imul_px (-511253649/10000000000) (-103789879/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (377006513/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2536062677/10000000000) := imul_nn (377006513/2000000000) (2536062677/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (299327827/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6273273417/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-4063773367/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-347435629/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-588119383/2500000000) (-374159783/10000000000) hM hS9 (by norm_num)
  have e2 := imul_px (-1918254479/156250000) (-20898494359/5000000000) hT hI9 (by norm_num)
  have e3 := icmul (-4601282841/10000000000) (-934108911/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-129722047029/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (-10776314353/2500000000) := iadd (-129722047029/10000000000) (-10776314353/2500000000) (iadd (-31280191047/2500000000) (-42171148501/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (900238833/400000000) (11844887737/1250000000) hT hS9 (by norm_num)
  have f2 := imul_nx (347435629/5000000000) (1523915013/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (3393058617/2000000000) (22824564093/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (-1683211647/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (77098937553/10000000000) := isub (-1683211647/5000000000) (77098937553/10000000000) (isub (19458140799/10000000000) (47032115319/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (25947469/10000000000) (191720119/10000000000) hM hr9 (by norm_num)
  have u2 := imul_nn (14173252229/5000000000) (38307755083/10000000000) hT hi9 (by norm_num)
  have hY := iadd (28372451927/10000000000) (19249737601/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-96532411/125000000) (-390189581/2500000000) hT hr9 (by norm_num)
  have v2 := imul_py (-59438969/625000000) (-471258141/10000000000) hM hi9 (by norm_num)
  have hYI := isub (-7251334739/10000000000) (-30486741/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-456897137587/2000000000) (-2262878776343/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (37594184027/10000000000) (75526041667/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (11743195719/5000000000) (23359032881/2000000000) hw hr9 (by norm_num)
  have g2 := imul_nn (3543313057/5000000000) (9576938771/5000000000) hwi hi9 (by norm_num)
  have hZ := iadd (1910813597/625000000) (135949041947/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-96532411/250000000) (-390189581/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_py (-144839972233/2500000000) (-85312003681/2000000000) hw hi9 (by norm_num)
  have hZI := isub (84539744393/2000000000) (578969699351/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-29737740227/2000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (-56032695949/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (852321171/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (86085435473/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (56032695949/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_neg (d := (56032695949/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (852321171/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (5/8) (3/4) (14501/960) (132791/524288) (56032695949/10000000000) (852321171/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (14501/960) ≤ t) (h4 : t ≤ (17479/1152)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14501/960) ≤ t ∧ t ≤ (17479/1152) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (1675221210881043669/160000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (6057759784511408743/576000000000000000) := imul_nn (1675221210881043669/160000000000000000) (6057759784511408743/576000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4390331/1048576) (4439621/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8623/2048) (24645/1048576) (by norm_num) hx2
  have hc2r : (-2508655649/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4603898547/10000000000) := cos_encl2 _ (8623/2048) (isub (-2508655649/5000000000) (-4603898547/10000000000) (imul_py (-2405634683/5000000000) (-4809940479/10000000000) pt24.1 hd2.1 (by norm_num)) (imul_nx (-51510483/2500000000) (51510483/2500000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-8879590127/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4325503671/5000000000) := sin_encl2 _ (8623/2048) (iadd (-8879590127/10000000000) (-4325503671/5000000000) (imul_py (-4383254701/5000000000) (-8764088067/10000000000) pt24.2 hd2.1 (by norm_num)) (imul_nx (-4523229/400000000) (4523229/400000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2508655649/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4603898547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-8879590127/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4325503671/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3547775679/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-779356693/2500000000) := imul_px (-3547775679/10000000000) (-779356693/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-3139409937/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1464458959/2500000000) := imul_px (-3139409937/5000000000) (-1464458959/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (6452224321/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1720643307/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-3139409937/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1464458959/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (7965488398981374089/480000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (19202644193645433521/1152000000000000000) := imul_nn (7965488398981374089/480000000000000000) (19202644193645433521/1152000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2111971/524288) (2150941/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4163/1024) (19485/524288) (by norm_num) hx3
  have hc3r : (-790521767/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5726922221/10000000000) := cos_encl2 _ (4163/1024) (isub (-790521767/1250000000) (-5726922221/10000000000) (imul_py (-6027629541/10000000000) (-94116669/156250000) pt27.1 hd3.1 (by norm_num)) (imul_nx (-59308919/2000000000) (59308919/2000000000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-8203218073/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3874838817/5000000000) := sin_encl2 _ (4163/1024) (iadd (-8203218073/10000000000) (-3874838817/5000000000) (imul_py (-7979203101/10000000000) (-3986846303/5000000000) pt27.2 hd3.1 (by norm_num)) (imul_nx (-56003743/2500000000) (56003743/2500000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-790521767/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-5726922221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-8203218073/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3874838817/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1825632353/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3087027349/10000000000) := imul_px (-1825632353/5000000000) (-3087027349/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-947226309/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-522171113/1250000000) := imul_px (-947226309/2000000000) (-522171113/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (560191923/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3795545879/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-11014951419/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-501760237/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (3350442421764334993/160000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1211551956901505681/57600000000000000) := imul_nn (3350442421764334993/160000000000000000) (1211551956901505681/57600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (2192265/1048576) (2290807/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (2189/1024) (49271/1048576) (by norm_num) hx4
  have hc4r : (-1441642013/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1241969427/2500000000) := cos_encl2 _ (2189/1024) (isub (-1441642013/2500000000) (-1241969427/2500000000) (imul_py (-2685093557/5000000000) (-2682129323/5000000000) pt30.1 hd4.1 (by norm_num)) (imul_px (-198190469/5000000000) (198190469/5000000000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (8174053671/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8688040281/10000000000) := sin_encl2 _ (2189/1024) (iadd (8174053671/10000000000) (8688040281/10000000000) (imul_nn (105329883/125000000) (527231457/625000000) pt30.2 hd4.1 (by norm_num)) (imul_nx (-252336969/10000000000) (252336969/10000000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-1441642013/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1241969427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (8174053671/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8688040281/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1441642357/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-455556249/2000000000) := imul_px (-1441642357/5000000000) (-455556249/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (3747818937/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4344021177/10000000000) := imul_nn (3747818937/10000000000) (4344021177/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (-82325099/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (758882317/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3633566241/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5691183563/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (7779486389397784889/320000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2813136527145119021/115200000000000000) := imul_nn (7779486389397784889/320000000000000000) (2813136527145119021/115200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2863249/524288) (2920303/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (353/64) (28527/524288) (by norm_num) hx5
  have hc5r : (6807597149/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7573888441/10000000000) := cos_encl2 _ (353/64) (isub (6807597149/10000000000) (7573888441/10000000000) (imul_nn (3592708357/5000000000) (1799017219/2500000000) pt33.1 hd5.1 (by norm_num)) (imul_nx (-75563913/2000000000) (75563913/2000000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-916920213/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6541993281/10000000000) := sin_encl2 _ (353/64) (iadd (-916920213/1250000000) (-6541993281/10000000000) (imul_py (-867977109/1250000000) (-6933538113/10000000000) pt33.2 hd5.1 (by norm_num)) (imul_px (-382368/9765625) (382368/9765625) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (6807597149/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (7573888441/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-916920213/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6541993281/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (2753106651/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (846786799/2500000000) := imul_nn (2753106651/10000000000) (846786799/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-656094951/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-529138397/2000000000) := imul_px (-656094951/2000000000) (-529138397/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (166923847/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (490491183/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-10547607237/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-2084218887/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (25982304063262481621/960000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (6263632752530545931/230400000000000000) := imul_nn (25982304063262481621/960000000000000000) (6263632752530545931/230400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (506503/262144) (538233/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (4081/2048) (15865/262144) (by norm_num) hx6
  have hc6r : (-2323448313/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-141404851/400000000) := cos_encl2 _ (4081/2048) (isub (-2323448313/5000000000) (-141404851/400000000) (imul_py (-409475841/1000000000) (-4087259491/10000000000) pt36.1 hd6.1 (by norm_num)) (imul_px (-69017277/1250000000) (69017277/1250000000) pt36.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (4429343187/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9371025093/10000000000) := sin_encl2 _ (4081/2048) (iadd (4429343187/5000000000) (9371025093/10000000000) (imul_nn (4553250929/5000000000) (9123209609/10000000000) pt36.2 hd6.1 (by norm_num)) (imul_nx (-61953871/2500000000) (61953871/2500000000) pt36.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-2323448313/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-141404851/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (4429343187/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9371025093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1897088227/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1290310027/10000000000) := imul_px (-1897088227/10000000000) (-1290310027/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1616698689/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3825706231/10000000000) := imul_nn (1616698689/5000000000) (3825706231/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (30947733/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3614601803/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-7314209859/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-4511169317/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7r : (28217643071437549879/960000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2834380291279449143/96000000000000000) := imul_nn (28217643071437549879/960000000000000000) (2834380291279449143/96000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (139601/32768) (143919/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (2215/512) (2159/32768) (by norm_num) hx7
  have hc7r : (-2188605471/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-393543771/1250000000) := cos_encl2 _ (2215/512) (isub (-2188605471/5000000000) (-393543771/1250000000) (imul_py (-3766868697/10000000000) (-3758692413/10000000000) pt39.1 hd7.1 (by norm_num)) (imul_nx (-122068449/2000000000) (122068449/2000000000) pt39.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9511595891/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4497555093/5000000000) := sin_encl2 _ (2215/512) (iadd (-9511595891/10000000000) (-4497555093/5000000000) (imul_py (-9263406513/10000000000) (-2310824891/2500000000) pt39.2 hd7.1 (by norm_num)) (imul_nx (-124094689/5000000000) (124094689/5000000000) pt39.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2188605471/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-393543771/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9511595891/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4497555093/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1654430853/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1053695717/10000000000) := imul_px (-1654430853/10000000000) (-1053695717/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3595046687/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-752625071/2500000000) := imul_px (-3595046687/10000000000) (-752625071/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (-110092191/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1280453043/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5454628273/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-7521669601/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp43 rp44 h1 h2
  have hx8r : (30153981795885743401/960000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (36346558707037427233/1152000000000000000) := imul_nn (30153981795885743401/960000000000000000) (36346558707037427233/1152000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3291069/524288) (3364931/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (1625/256) (36931/524288) (by norm_num) hx8
  have hc8r : (1981816997/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10024606753/10000000000) := cos_encl2 _ (1625/256) (isub (1981816997/2000000000) (10024606753/10000000000) (imul_nn (2488616763/2500000000) (4989612343/5000000000) pt42.1 hd8.1 (by norm_num)) (imul_px (-45382067/10000000000) (45382067/10000000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-60274971/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (336800601/2500000000) := sin_encl2 _ (1625/256) (iadd (-60274971/10000000000) (336800601/2500000000) (imul_nn (321332267/5000000000) (644262899/10000000000) pt42.2 hd8.1 (by norm_num)) (imul_px (-140587901/2000000000) (140587901/2000000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1981816997/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (10024606753/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-60274971/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (336800601/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (3076417357/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (3544235141/10000000000) := imul_nn (3076417357/10000000000) (3544235141/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-21310429/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (476308171/10000000000) := imul_px (-21310429/10000000000) (476308171/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2195679829/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6105141227/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-437222679/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-704536143/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp46 rp47 h1 h2
  have hx9r : (7965488398984738321/240000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (38405288387275363169/1152000000000000000) := imul_nn (7965488398984738321/240000000000000000) (38405288387275363169/1152000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (232431/131072) (251921/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (473/256) (9745/131072) (by norm_num) hx9
  have hc9r : (-862134127/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-402127791/2000000000) := cos_encl2 _ (473/256) (isub (-862134127/2500000000) (-402127791/2000000000) (imul_py (-341670629/1250000000) (-2725810431/10000000000) pt45.1 hd9.1 (by norm_num)) (imul_px (-178792869/2500000000) (178792869/2500000000) pt45.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (9389377369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4911203111/5000000000) := sin_encl2 _ (473/256) (iadd (9389377369/10000000000) (4911203111/5000000000) (imul_nn (4796299411/5000000000) (9619184769/10000000000) pt45.2 hd9.1 (by norm_num)) (imul_nx (-203221453/10000000000) (203221453/10000000000) pt45.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-862134127/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-402127791/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (9389377369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4911203111/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-574756359/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-18256707/312500000) := imul_px (-574756359/5000000000) (-18256707/312500000) hp9 hc9 (by norm_num)
  have hi9 : (109127729/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (3274136969/10000000000) := imul_nn (109127729/400000000) (3274136969/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1046167111/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5520926603/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-6561899/8000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3771224461/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-1380231651/5000000000) (-457698111/10000000000) hM hS9 (by norm_num)
  have e2 := imul_px (-24890501871/2000000000) (-11393026231/2000000000) hT hI9 (by norm_num)
  have e3 := icmul (-5172807231/5000000000) (-164310363/312500000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-137558587119/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (-31340380441/5000000000) := iadd (-137558587119/10000000000) (-31340380441/5000000000) (iadd (-127212972657/10000000000) (-28711414633/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15802572163/10000000000) (10470950097/1250000000) hT hS9 (by norm_num)
  have f2 := imul_nx (1649910701/10000000000) (6561899/16000000) hM hI9 (by norm_num)
  have f3 := icmul (982149561/400000000) (29467232721/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (-17765847433/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (1151279021/200000000) := isub (-17765847433/10000000000) (1151279021/200000000) (isub (1462673161/1250000000) (3284707603/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (127796949/5000000000) (574756359/10000000000) hM hr9 (by norm_num)
  have u2 := imul_nn (41209927037/10000000000) (620970487/125000000) hT hi9 (by norm_num)
  have hY := iadd (8293104187/2000000000) (50252395319/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1744126111/1000000000) (-4412341803/5000000000) hT hr9 (by norm_num)
  have v2 := imul_py (-327413697/2000000000) (-238716907/2000000000) hM hi9 (by norm_num)
  have hYI := isub (-649907063/400000000) (-7187615121/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-23049338183/100000000) (-1141930343967/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (948296441/500000000) hT h2s (by norm_num)
  have g1 := imul_nx (66713240653/5000000000) (264955073829/10000000000) hw hr9 (by norm_num)
  have g2 := imul_nn (0) (6209704871/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (66713240653/5000000000) (2711647787/100000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2180157639/10000000000) (0) hwi hr9 (by norm_num)
  have g4 := imul_py (-4716668141/62500000) (-311540662783/5000000000) hw hi9 (by norm_num)
  have hZI := isub (620901167927/10000000000) (4716668141/62500000) g3 g4 (by norm_num)
  have hPR2 : (-161449354397/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (-80902736361/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1684590997/2000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (18168861461/2500000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (80902736361/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_neg (d := (80902736361/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 9 σ t (1/2) (9/16) (17479/1152) (699051/2097152) (80902736361/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (14501/960) ≤ t) (h4 : t ≤ (17479/1152)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14501/960) ≤ t ∧ t ≤ (17479/1152) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2r : (1675221210881043669/160000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (6057759784511408743/576000000000000000) := imul_nn (1675221210881043669/160000000000000000) (6057759784511408743/576000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4390331/1048576) (4439621/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8623/2048) (24645/1048576) (by norm_num) hx2
  have hc2r : (-2508655649/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4603898547/10000000000) := cos_encl2 _ (8623/2048) (isub (-2508655649/5000000000) (-4603898547/10000000000) (imul_py (-2405634683/5000000000) (-4809940479/10000000000) pt24.1 hd2.1 (by norm_num)) (imul_nx (-51510483/2500000000) (51510483/2500000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-8879590127/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4325503671/5000000000) := sin_encl2 _ (8623/2048) (iadd (-8879590127/10000000000) (-4325503671/5000000000) (imul_py (-4383254701/5000000000) (-8764088067/10000000000) pt24.2 hd2.1 (by norm_num)) (imul_nx (-4523229/400000000) (4523229/400000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2508655649/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4603898547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-8879590127/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4325503671/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-849340363/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2985258139/10000000000) := imul_px (-849340363/2500000000) (-2985258139/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1503154549/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-5609482881/10000000000) := imul_px (-1503154549/2500000000) (-5609482881/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1650659637/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7014741861/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1503154549/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-5609482881/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp50 rp51 h1 h2
  have hx3r : (7965488398981374089/480000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (19202644193645433521/1152000000000000000) := imul_nn (7965488398981374089/480000000000000000) (19202644193645433521/1152000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2111971/524288) (2150941/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4163/1024) (19485/524288) (by norm_num) hx3
  have hc3r : (-790521767/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5726922221/10000000000) := cos_encl2 _ (4163/1024) (isub (-790521767/1250000000) (-5726922221/10000000000) (imul_py (-6027629541/10000000000) (-94116669/156250000) pt27.1 hd3.1 (by norm_num)) (imul_nx (-59308919/2000000000) (59308919/2000000000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-8203218073/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3874838817/5000000000) := sin_encl2 _ (4163/1024) (iadd (-8203218073/10000000000) (-3874838817/5000000000) (imul_py (-7979203101/10000000000) (-3986846303/5000000000) pt27.2 hd3.1 (by norm_num)) (imul_nx (-56003743/2500000000) (56003743/2500000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-790521767/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-5726922221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-8203218073/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3874838817/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3408970571/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-576435001/2000000000) := imul_px (-3408970571/10000000000) (-576435001/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2210923387/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-48752031/125000000) := imul_px (-2210923387/5000000000) (-48752031/125000000) hp3 hs3 (by norm_num)
  have hS3 : (3193667977/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (516570857/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1043446497/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-9509645361/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp52 rp53 h1 h2
  have hx4r : (3350442421764334993/160000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1211551956901505681/57600000000000000) := imul_nn (3350442421764334993/160000000000000000) (1211551956901505681/57600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (2192265/1048576) (2290807/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (2189/1024) (49271/1048576) (by norm_num) hx4
  have hc4r : (-1441642013/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1241969427/2500000000) := cos_encl2 _ (2189/1024) (isub (-1441642013/2500000000) (-1241969427/2500000000) (imul_py (-2685093557/5000000000) (-2682129323/5000000000) pt30.1 hd4.1 (by norm_num)) (imul_px (-198190469/5000000000) (198190469/5000000000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (8174053671/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8688040281/10000000000) := sin_encl2 _ (2189/1024) (iadd (8174053671/10000000000) (8688040281/10000000000) (imul_nn (105329883/125000000) (527231457/625000000) pt30.2 hd4.1 (by norm_num)) (imul_nx (-252336969/10000000000) (252336969/10000000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-1441642013/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1241969427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (8174053671/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8688040281/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1321991993/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-261091821/1250000000) := imul_px (-1321991993/5000000000) (-261091821/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (3436765047/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (497935669/1250000000) := imul_nn (3436765047/10000000000) (497935669/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (549683991/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (63869759/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-6997699923/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5526160009/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp54 rp55 h1 h2
  have hx5r : (7779486389397784889/320000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2813136527145119021/115200000000000000) := imul_nn (7779486389397784889/320000000000000000) (2813136527145119021/115200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2863249/524288) (2920303/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (353/64) (28527/524288) (by norm_num) hx5
  have hc5r : (6807597149/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7573888441/10000000000) := cos_encl2 _ (353/64) (isub (6807597149/10000000000) (7573888441/10000000000) (imul_nn (3592708357/5000000000) (1799017219/2500000000) pt33.1 hd5.1 (by norm_num)) (imul_nx (-75563913/2000000000) (75563913/2000000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-916920213/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6541993281/10000000000) := sin_encl2 _ (353/64) (iadd (-916920213/1250000000) (-6541993281/10000000000) (imul_py (-867977109/1250000000) (-6933538113/10000000000) pt33.2 hd5.1 (by norm_num)) (imul_px (-382368/9765625) (382368/9765625) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (6807597149/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (7573888441/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-916920213/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6541993281/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (2489645037/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (3063009981/10000000000) := imul_nn (2489645037/10000000000) (3063009981/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-296654569/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2392509537/10000000000) := imul_px (-296654569/1000000000) (-2392509537/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (759832257/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5106842269/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-9964245613/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3959334773/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6r : (25982304063262481621/960000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (6263632752530545931/230400000000000000) := imul_nn (25982304063262481621/960000000000000000) (6263632752530545931/230400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (506503/262144) (538233/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (4081/2048) (15865/262144) (by norm_num) hx6
  have hc6r : (-2323448313/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-141404851/400000000) := cos_encl2 _ (4081/2048) (isub (-2323448313/5000000000) (-141404851/400000000) (imul_py (-409475841/1000000000) (-4087259491/10000000000) pt36.1 hd6.1 (by norm_num)) (imul_px (-69017277/1250000000) (69017277/1250000000) pt36.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (4429343187/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9371025093/10000000000) := sin_encl2 _ (4081/2048) (iadd (4429343187/5000000000) (9371025093/10000000000) (imul_nn (4553250929/5000000000) (9123209609/10000000000) pt36.2 hd6.1 (by norm_num)) (imul_nx (-61953871/2500000000) (61953871/2500000000) pt36.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-2323448313/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-141404851/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (4429343187/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9371025093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1696106511/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1153611511/10000000000) := imul_px (-1696106511/10000000000) (-1153611511/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1445421781/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (684080493/2000000000) := imul_nn (1445421781/5000000000) (684080493/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1343222517/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1976615379/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-7073402051/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-4498267081/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (28217643071437549879/960000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2834380291279449143/96000000000000000) := imul_nn (28217643071437549879/960000000000000000) (2834380291279449143/96000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (139601/32768) (143919/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (2215/512) (2159/32768) (by norm_num) hx7
  have hc7r : (-2188605471/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-393543771/1250000000) := cos_encl2 _ (2215/512) (isub (-2188605471/5000000000) (-393543771/1250000000) (imul_py (-3766868697/10000000000) (-3758692413/10000000000) pt39.1 hd7.1 (by norm_num)) (imul_nx (-122068449/2000000000) (122068449/2000000000) pt39.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9511595891/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4497555093/5000000000) := sin_encl2 _ (2215/512) (iadd (-9511595891/10000000000) (-4497555093/5000000000) (imul_py (-9263406513/10000000000) (-2310824891/2500000000) pt39.2 hd7.1 (by norm_num)) (imul_nx (-124094689/5000000000) (124094689/5000000000) pt39.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2188605471/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-393543771/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9511595891/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4497555093/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-732487221/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-933031969/10000000000) := imul_px (-732487221/5000000000) (-933031969/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3183361521/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1332876733/5000000000) := imul_px (-3183361521/10000000000) (-1332876733/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (-4870077/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3020198789/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-2564190893/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-7164020547/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp60 rp61 h1 h2
  have hx8r : (30153981795885743401/960000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (36346558707037427233/1152000000000000000) := imul_nn (30153981795885743401/960000000000000000) (36346558707037427233/1152000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3291069/524288) (3364931/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (1625/256) (36931/524288) (by norm_num) hx8
  have hc8r : (1981816997/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10024606753/10000000000) := cos_encl2 _ (1625/256) (isub (1981816997/2000000000) (10024606753/10000000000) (imul_nn (2488616763/2500000000) (4989612343/5000000000) pt42.1 hd8.1 (by norm_num)) (imul_px (-45382067/10000000000) (45382067/10000000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-60274971/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (336800601/2500000000) := sin_encl2 _ (1625/256) (iadd (-60274971/10000000000) (336800601/2500000000) (imul_nn (321332267/5000000000) (644262899/10000000000) pt42.2 hd8.1 (by norm_num)) (imul_px (-140587901/2000000000) (140587901/2000000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1981816997/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (10024606753/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-60274971/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (336800601/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (270148171/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (3112285733/10000000000) := imul_nn (270148171/1000000000) (3112285733/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-18713247/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (104564671/2500000000) := imul_px (-18713247/10000000000) (104564671/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (515945957/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3066242261/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-10275476819/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-6745761863/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-2682961979/10000000000) (-967398669/10000000000) hM hS8 (by norm_num)
  have e2 := imul_px (-155907169549/10000000000) (-101896138307/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (270148171/125000000) (3112285733/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (-17122284731/1250000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (-9745656389/1250000000) := iadd (-17122284731/1250000000) (-9745656389/1250000000) (iadd (-19823766441/1250000000) (-6428971061/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19483677923/5000000000) (18609322389/2000000000) hT hS8 (by norm_num)
  have f2 := imul_nx (1264830349/5000000000) (4495521109/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (-18713247/1250000000) (104564671/312500000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (6225153053/2000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (90666657223/10000000000) := isub (6225153053/2000000000) (90666657223/10000000000) (isub (34471834737/10000000000) (90516951247/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1361625009/10000000000) (-1013055641/10000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-283931289/10000000000) (793266443/1250000000) hT hi8 (by norm_num)
  have hY := iadd (-822778149/5000000000) (5333075903/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (20403222019/5000000000) (47221911743/10000000000) hT hr8 (by norm_num)
  have v2 := imul_nx (-7319527/400000000) (4093523/5000000000) hM hi8 (by norm_num)
  have hYI := isub (1274945531/312500000) (23702449959/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-23048556933/100000000) (-1141891281467/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1180094401/625000000) (37931857639/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-717336949089/10000000000) (-308479841169/5000000000) hw hr8 (by norm_num)
  have g2 := imul_px (-70982823/10000000000) (793266443/5000000000) hwi hi8 (by norm_num)
  have hZ := iadd (-89675991489/1250000000) (-153843287363/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (39850043/78125000) (737842371/625000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (-96402590909/10000000000) (4313133389/10000000000) hw hi8 (by norm_num)
  have hZI := isub (157534423/2000000000) (21641613769/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-147117815091/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (-5222038121/625000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7431520223/10000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (71394696111/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5222038121/625000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_neg (d := (5222038121/625000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (7431520223/10000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (9/16) (5/8) (17479/1152) (1302183/4194304) (5222038121/625000000) (7431520223/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (17479/1152) ≤ t) (h4 : t ≤ (10973/720)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (17479/1152) ≤ t ∧ t ≤ (10973/720) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp63 rp64 h1 h2
  have hx2r : (673084420499500317/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3802952006147015741/360000000000000000) := imul_nn (673084420499500317/64000000000000000) (3802952006147015741/360000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4439417/1048576) (4488839/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8719/2048) (24711/1048576) (by norm_num) hx2
  have hc2r : (-921376911/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2091152341/5000000000) := cos_encl2 _ (8719/2048) (isub (-921376911/2000000000) (-2091152341/5000000000) (imul_py (-2197602429/5000000000) (-4393984379/10000000000) pt62.1 hd2.1 (by norm_num)) (imul_nx (-211679697/10000000000) (211679697/10000000000) pt62.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-454295207/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8876252931/10000000000) := sin_encl2 _ (8719/2048) (iadd (-454295207/500000000) (-8876252931/10000000000) (imul_py (-449116283/500000000) (-8979831411/10000000000) pt62.2 hd2.1 (by norm_num)) (imul_nx (-1294731/125000000) (1294731/125000000) pt62.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-921376911/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2091152341/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-454295207/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8876252931/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1628780039/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1355944203/5000000000) := imul_px (-1628780039/5000000000) (-1355944203/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-3212352973/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-287776827/500000000) := imul_px (-3212352973/5000000000) (-287776827/500000000) hp2 hs2 (by norm_num)
  have hS2 : (3371219961/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3644055797/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-3212352973/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-287776827/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp66 rp67 h1 h2
  have hx3r : (9601322096806802131/576000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12055072643564926027/720000000000000000) := imul_nn (9601322096806802131/576000000000000000) (12055072643564926027/720000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (4301791/1048576) (4379681/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4239/1024) (38945/1048576) (by norm_num) hx3
  have hc3r : (-1146302311/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5103496291/10000000000) := cos_encl2 _ (4239/1024) (isub (-1146302311/2000000000) (-5103496291/10000000000) (imul_py (-1354843213/2500000000) (-2707817497/5000000000) pt65.1 hd3.1 (by norm_num)) (imul_nx (-312138703/10000000000) (312138703/10000000000) pt65.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-8605469401/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1024639083/1250000000) := sin_encl2 _ (4239/1024) (iadd (-8605469401/10000000000) (-1024639083/1250000000) (imul_py (-8404189307/10000000000) (-4199196379/5000000000) pt65.2 hd3.1 (by norm_num)) (imul_nx (-100640047/5000000000) (100640047/5000000000) pt65.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1146302311/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-5103496291/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-8605469401/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1024639083/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-661818141/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-642106217/2500000000) := imul_px (-661818141/2000000000) (-642106217/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-198734861/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4125342081/10000000000) := imul_px (-198734861/400000000) (-4125342081/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3433349217/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2359843363/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-11393077471/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-9880878621/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp69 rp70 h1 h2
  have hx4r : (4038506522999711147/192000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (760590401228915947/36000000000000000) := imul_nn (4038506522999711147/192000000000000000) (760590401228915947/36000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1145021/524288) (1194307/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (4569/2048) (24643/524288) (by norm_num) hx4
  have hc4r : (-3251855043/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2877195909/5000000000) := cos_encl2 _ (4569/2048) (isub (-3251855043/5000000000) (-2877195909/5000000000) (imul_py (-3066218997/5000000000) (-612566391/1000000000) pt68.1 hd4.1 (by norm_num)) (imul_px (-92818023/2500000000) (92818023/2500000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (7601969783/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8187178617/10000000000) := sin_encl2 _ (4569/2048) (iadd (7601969783/10000000000) (8187178617/10000000000) (imul_nn (7890211493/10000000000) (7898936907/10000000000) pt68.2 hd4.1 (by norm_num)) (imul_nx (-28824171/1000000000) (28824171/1000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-3251855043/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2877195909/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (7601969783/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8187178617/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-3251855819/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-302427863/1250000000) := imul_px (-3251855819/10000000000) (-302427863/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (3196233483/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (818718057/2000000000) := imul_nn (3196233483/10000000000) (818718057/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (90746699/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1150131911/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2049210997/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-361705521/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp72 rp73 h1 h2
  have hx5r : (9377121757139775331/384000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1766036221314914527/72000000000000000) := imul_nn (9377121757139775331/384000000000000000) (1766036221314914527/72000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (5840599/1048576) (5954857/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (11519/2048) (57129/1048576) (by norm_num) hx5
  have hc5r : (7562840981/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (824151777/1000000000) := cos_encl2 _ (11519/2048) (isub (7562840981/10000000000) (824151777/1000000000) (imul_nn (3948155467/5000000000) (7908047817/10000000000) pt71.1 hd5.1 (by norm_num)) (imul_nx (-333469953/10000000000) (333469953/10000000000) pt71.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-6551534481/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1420187637/2500000000) := sin_encl2 _ (11519/2048) (iadd (-6551534481/10000000000) (-1420187637/2500000000) (imul_py (-6120684581/10000000000) (-95493757/156250000) pt71.2 hd5.1 (by norm_num)) (imul_px (-4308499/100000000) (4308499/100000000) pt71.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (7562840981/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (824151777/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-6551534481/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1420187637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (2765849551/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (115178757/312500000) := imul_nn (2765849551/10000000000) (115178757/312500000) hp5 hc5 (by norm_num)
  have hi5 : (-732484107/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2077539563/10000000000) := imul_px (-732484107/2500000000) (-2077539563/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2947342949/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2992992023/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-21731993/19531250) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-7864827899/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp75 rp76 h1 h2
  have hx6r : (31318163762620847959/1152000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (3932195331169842697/144000000000000000) := imul_nn (31318163762620847959/1152000000000000000) (3932195331169842697/144000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (33639/16384) (35625/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (4329/2048) (993/16384) (by norm_num) hx6
  have hc6r : (-710718641/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1159609581/2500000000) := cos_encl2 _ (4329/2048) (isub (-710718641/1250000000) (-1159609581/2500000000) (imul_py (-1291709647/2500000000) (-10072947/19531250) pt74.1 hd6.1 (by norm_num)) (imul_px (-25945527/500000000) (25945527/500000000) pt74.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (205822157/250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8874913901/10000000000) := sin_encl2 _ (4329/2048) (iadd (205822157/250000000) (8874913901/10000000000) (imul_nn (8546037569/10000000000) (2140440653/2500000000) pt74.2 hd6.1 (by norm_num)) (imul_nx (-313151289/10000000000) (313151289/10000000000) pt74.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-710718641/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1159609581/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (205822157/250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8874913901/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-580299531/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-378413881/2500000000) := imul_px (-580299531/2500000000) (-378413881/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (1343313517/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1811584809/5000000000) := imul_nn (1343313517/5000000000) (1811584809/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (25045793/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2236164261/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4220076691/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-4241658281/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp78 rp79 h1 h2
  have hx7r : (34012563495321490541/1152000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1779372672132810541/60000000000000000) := imul_nn (34012563495321490541/1152000000000000000) (1779372672132810541/60000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (575611/131072) (592901/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (9129/2048) (8645/131072) (by norm_num) hx7
  have hc7r : (-3159445611/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23468151/125000000) := cos_encl2 _ (9129/2048) (isub (-3159445611/10000000000) (-23468151/125000000) (imul_py (-2521190773/10000000000) (-1257853459/5000000000) pt77.1 hd7.1 (by norm_num)) (imul_nx (-319127419/5000000000) (319127419/5000000000) pt77.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-4921625067/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4744812913/5000000000) := sin_encl2 _ (9129/2048) (iadd (-4921625067/5000000000) (-4744812913/5000000000) (imul_py (-9676962183/10000000000) (-9655913777/10000000000) pt77.2 hd7.1 (by norm_num)) (imul_nx (-166287951/10000000000) (166287951/10000000000) pt77.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3159445611/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-23468151/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-4921625067/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4744812913/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1194158647/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-278196947/5000000000) := imul_px (-1194158647/10000000000) (-278196947/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-29065627/78125000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1406153033/5000000000) := imul_px (-29065627/78125000) (-1406153033/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (-284006911/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (978983657/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6080276819/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-7053964347/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp81 rp82 h1 h2
  have hx8r : (36346558707005510579/1152000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (22817712036862617371/720000000000000000) := imul_nn (36346558707005510579/1152000000000000000) (22817712036862617371/720000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 5 (70679/524288) (144361/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (105/512) (36841/524288) (by norm_num) hx8
  have hc8r : (1924636423/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9933548383/10000000000) := cos_encl2 _ (105/512) (isub (1924636423/2000000000) (9933548383/10000000000) (imul_nn (9766279719/10000000000) (9790450779/10000000000) pt80.1 hd8.1 (by norm_num)) (imul_px (-35774401/2500000000) (35774401/2500000000) pt80.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (671723637/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1362199029/5000000000) := sin_encl2 _ (105/512) (iadd (671723637/5000000000) (1362199029/5000000000) (imul_nn (2031408847/10000000000) (407287297/2000000000) pt80.2 hd8.1 (by norm_num)) (imul_px (-687961573/10000000000) (687961573/10000000000) pt80.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (1924636423/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (9933548383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (671723637/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1362199029/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1311768469/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (878010283/2500000000) := imul_nn (1311768469/5000000000) (878010283/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (183129837/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (963220561/10000000000) := imul_nn (183129837/5000000000) (963220561/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (513880779/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (92849697/125000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2948573491/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-3045371893/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp84 rp85 h1 h2
  have hx9r : (9601322096810857259/288000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (24110145287120119003/720000000000000000) := imul_nn (9601322096810857259/288000000000000000) (24110145287120119003/720000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (2015147/1048576) (2170965/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (511/256) (77909/1048576) (by norm_num) hx9
  have hc9r : (-4802726199/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3437719867/10000000000) := cos_encl2 _ (511/256) (isub (-4802726199/10000000000) (-3437719867/10000000000) (imul_py (-1031479319/2500000000) (-411452879/1000000000) pt83.1 hd9.1 (by norm_num)) (imul_px (-676808923/10000000000) (676808923/10000000000) pt83.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (109718279/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9415715469/10000000000) := sin_encl2 _ (511/256) (iadd (109718279/125000000) (9415715469/10000000000) (imul_nn (22710043/25000000) (9109160589/10000000000) pt83.2 hd9.1 (by norm_num)) (imul_nx (-59874/1953125) (59874/1953125) pt83.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-4802726199/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3437719867/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (109718279/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (9415715469/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1600909497/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-174140061/2000000000) := imul_px (-1600909497/10000000000) (-174140061/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (2223141913/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (78464333/250000000) := imul_nn (2223141913/10000000000) (78464333/250000000) hp9 hs9 (by norm_num)
  have hS9 : (454613619/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1311455091/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-9571152051/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1476085233/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp87 rp88 h1 h2
  have hx10r : (4024688484042656969/115200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4211044370905575779/120000000000000000) := imul_nn (4024688484042656969/115200000000000000) (4211044370905575779/120000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (115349/32768) (120459/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (7369/2048) (2555/32768) (by norm_num) hx10
  have hc10r : (-9319525433/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8604748657/10000000000) := cos_encl2 _ (7369/2048) (isub (-9319525433/10000000000) (-8604748657/10000000000) (imul_py (-8975779551/10000000000) (-8948494539/10000000000) pt86.1 hd10.1 (by norm_num)) (imul_nx (-171872941/5000000000) (171872941/5000000000) pt86.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-638552617/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3695293221/10000000000) := sin_encl2 _ (7369/2048) (iadd (-638552617/1250000000) (-3695293221/10000000000) (imul_py (-4408557753/10000000000) (-1098789101/2500000000) pt86.2 hd10.1 (by norm_num)) (imul_nx (-699863183/10000000000) (699863183/10000000000) pt86.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-9319525433/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8604748657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-638552617/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3695293221/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-2947094077/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2040505989/10000000000) := imul_px (-2947094077/10000000000) (-2040505989/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1615425291/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-876291481/10000000000) := imul_px (-1615425291/10000000000) (-876291481/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-1246240229/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2258384733/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-5593288671/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-3828461947/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp90 rp91 h1 h2
  have hx11r : (20956405736613174443/576000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2923567203158479211/80000000000000000) := imul_nn (20956405736613174443/576000000000000000) (2923567203158479211/80000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2603991/524288) (2689065/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (5169/1024) (42537/524288) (by norm_num) hx11
  have hc11r : (78597533/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4058163917/10000000000) := cos_encl2 _ (5169/1024) (isub (78597533/312500000) (4058163917/10000000000) (imul_nn (410153119/1250000000) (3292060021/10000000000) pt89.1 hd11.1 (by norm_num)) (imul_nx (-95762987/1250000000) (95762987/1250000000) pt89.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-9709675599/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4572204403/5000000000) := sin_encl2 _ (5169/1024) (iadd (-9709675599/10000000000) (-4572204403/5000000000) (imul_py (-9442581259/10000000000) (-4705751573/5000000000) pt89.2 hd11.1 (by norm_num)) (imul_px (-13354717/500000000) (13354717/500000000) pt89.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (78597533/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (4058163917/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-9709675599/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4572204403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (561937701/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (611791477/5000000000) := imul_nn (561937701/10000000000) (611791477/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (-292757853/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-2043077827/10000000000) := imul_px (-292757853/1000000000) (-2043077827/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-1930542757/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (287017621/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-441067371/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2935769887/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp93 rp94 h1 h2
  have hx12r : (43433683331628074177/1152000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (27266880668133522889/720000000000000000) := imul_nn (43433683331628074177/1152000000000000000) (27266880668133522889/720000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 6 (3915/1048576) (180405/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (45/512) (88245/1048576) (by norm_num) hx12
  have hc12r : (394090193/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10035271961/10000000000) := cos_encl2 _ (45/512) (isub (394090193/400000000) (10035271961/10000000000) (imul_nn (4963062869/5000000000) (1245175131/1250000000) pt92.1 hd12.1 (by norm_num)) (imul_px (-73870913/10000000000) (73870913/10000000000) pt92.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (4543153/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (85804833/500000000) := sin_encl2 _ (45/512) (iadd (4543153/1250000000) (85804833/500000000) (imul_nn (874666753/10000000000) (877775131/10000000000) pt92.2 hd12.1 (by norm_num)) (imul_px (-838321529/10000000000) (838321529/10000000000) pt92.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (394090193/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (10035271961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (4543153/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (85804833/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (2084716623/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (2896935227/10000000000) := imul_nn (2084716623/10000000000) (2896935227/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (7690573/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (495394733/10000000000) := imul_nn (7690573/10000000000) (495394733/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (77086933/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (8637287647/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-14106465299/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-5376145041/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-269915239/625000000) (-57815199/10000000000) hM hS12 (by norm_num)
  have e2 := imul_px (-10749322481/500000000) (-10196358417/1250000000) hT hI12 (by norm_num)
  have e3 := icmul (6254149869/2500000000) (8690805681/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-12143030873/625000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-46865459811/10000000000) := iadd (-12143030873/625000000) (-46865459811/10000000000) (iadd (-54826273361/2500000000) (-16325736507/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1169620227/5000000000) (131634662987/10000000000) hT hS12 (by norm_num)
  have f2 := imul_nx (201605439/1000000000) (141064653/200000000) hM hI12 (by norm_num)
  have f3 := icmul (23071719/2500000000) (1486184199/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-333085281/312500000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (129526321721/10000000000) := isub (-333085281/312500000) (129526321721/10000000000) (isub (-1178498049/2500000000) (129618608597/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-724233807/5000000000) (-781768733/10000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (7292943/625000000) (7549953341/10000000000) hT hi12 (by norm_num)
  have hY := iadd (-665890263/5000000000) (211505769/312500000) u1 u2 (by norm_num)
  have v1 := imul_nn (988464677/312500000) (11037524391/2500000000) hT hr12 (by norm_num)
  have v2 := imul_py (-247697367/10000000000) (-720991/2500000000) hM hi12 (by norm_num)
  have hYI := isub (7908438407/2500000000) (44397794931/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2325785667439/10000000000) (-2303996318299/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (7620138889/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-336882521523/5000000000) (-60039742801/1250000000) hw hr12 (by norm_num)
  have g2 := imul_nn (0) (117968021/625000000) hwi hi12 (by norm_num)
  have hZ := iadd (-336882521523/5000000000) (-59803806759/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (1379690549/1250000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-57609098487/5000000000) (-1771905187/10000000000) hw hi12 (by norm_num)
  have hZI := isub (1771905187/10000000000) (63127860683/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-202351510183/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-6190250407/1250000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-32845321561/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (458344883/40000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6190250407/1250000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (6190250407/1250000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 12 σ t (1/2) (5/8) (10973/720) (151349/524288) (6190250407/1250000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (14501/960) ≤ t) (h4 : t ≤ (10973/720)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14501/960) ≤ t ∧ t ≤ (10973/720) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1675221210881043669/160000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3802952006147015741/360000000000000000) := imul_nn (1675221210881043669/160000000000000000) (3802952006147015741/360000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4390331/1048576) (4488773/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8671/2048) (49221/1048576) (by norm_num) hx2
  have hc2r : (-5021188449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1045685529/2500000000) := cos_encl2 _ (8671/2048) (isub (-5021188449/10000000000) (-1045685529/2500000000) (imul_py (-2302250859/5000000000) (-4599428847/10000000000) pt95.1 hd2.1 (by norm_num)) (imul_nx (-416686731/10000000000) (416686731/10000000000) pt95.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2273248633/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67585443/78125000) := sin_encl2 _ (8671/2048) (iadd (-2273248633/2500000000) (-67585443/78125000) (imul_py (-8876855521/10000000000) (-1773415143/2000000000) pt95.2 hd2.1 (by norm_num)) (imul_nx (-216139011/10000000000) (216139011/10000000000) pt95.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-5021188449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1045685529/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2273248633/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-67585443/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-813959649/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-621768191/2500000000) := imul_px (-813959649/2500000000) (-621768191/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-5896078757/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-80373071/156250000) := imul_px (-5896078757/10000000000) (-80373071/156250000) hp2 hs2 (by norm_num)
  have hS2 : (1686040351/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1878231809/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5896078757/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-80373071/156250000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7965488398981374089/480000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12055072643564926027/720000000000000000) := imul_nn (7965488398981374089/480000000000000000) (12055072643564926027/720000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (4223967/1048576) (4379681/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4201/1024) (77857/1048576) (by norm_num) hx3
  have hc3r : (-6336098691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2551501059/5000000000) := cos_encl2 _ (4201/1024) (isub (-6336098691/10000000000) (-2551501059/5000000000) (imul_py (-715930549/1250000000) (-5711656417/10000000000) pt96.1 hd3.1 (by norm_num)) (imul_nx (-608654299/10000000000) (608654299/10000000000) pt96.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-269456371/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1937369871/2500000000) := sin_encl2 _ (4201/1024) (iadd (-269456371/312500000) (-1937369871/2500000000) (imul_py (-4098669929/5000000000) (-4087371749/5000000000) pt96.2 hd3.1 (by norm_num)) (imul_nx (-212632007/5000000000) (212632007/5000000000) pt96.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6336098691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2551501059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-269456371/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1937369871/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1594377869/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-559660529/2500000000) := imul_px (-1594377869/5000000000) (-559660529/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-1084870159/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-679925689/2000000000) := imul_px (-1084870159/2500000000) (-679925689/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (1777702833/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16482141/31250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-10235559393/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-8543504989/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (3350442421764334993/160000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (760590401228915947/36000000000000000) := imul_nn (3350442421764334993/160000000000000000) (760590401228915947/36000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (2192265/1048576) (2389111/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (2237/1024) (98423/1048576) (by norm_num) hx4
  have hc4r : (-6526882547/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2483439899/5000000000) := cos_encl2 _ (2237/1024) (isub (-6526882547/10000000000) (-2483439899/5000000000) (imul_py (-575956713/1000000000) (-1146839043/2000000000) pt97.1 hd4.1 (by norm_num)) (imul_px (-767315417/10000000000) (767315417/10000000000) pt97.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1519635483/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8715414979/10000000000) := sin_encl2 _ (2237/1024) (iadd (1519635483/2000000000) (8715414979/10000000000) (imul_nn (8138790471/10000000000) (8174801923/10000000000) pt97.2 hd4.1 (by norm_num)) (imul_nx (-8447079/156250000) (8447079/156250000) pt97.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-6526882547/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2483439899/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1519635483/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8715414979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1372108541/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1756056423/10000000000) := imul_px (-1372108541/5000000000) (-1756056423/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2686360209/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (91609549/250000000) := imul_nn (2686360209/10000000000) (91609549/250000000) hp4 hs4 (by norm_num)
  have hS4 : (101398573/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3518228697/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-471824949/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4879123029/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (7779486389397784889/320000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1766036221314914527/72000000000000000) := imul_nn (7779486389397784889/320000000000000000) (1766036221314914527/72000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (5726189/1048576) (5954579/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (11407/2048) (114195/1048576) (by norm_num) hx5
  have hc5r : (680417517/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1034289707/1250000000) := cos_encl2 _ (11407/2048) (isub (680417517/1000000000) (1034289707/1250000000) (imul_nn (751682557/1000000000) (945208407/1250000000) pt98.1 hd5.1 (by norm_num)) (imul_nx (-890813/12500000) (890813/12500000) pt98.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-7367292209/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1136296473/2000000000) := sin_encl2 _ (11407/2048) (iadd (-7367292209/10000000000) (-1136296473/2000000000) (imul_py (-6543790057/10000000000) (-6504984517/10000000000) pt98.2 hd5.1 (by norm_num)) (imul_px (-102937769/1250000000) (102937769/1250000000) pt98.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (680417517/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1034289707/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-7367292209/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1136296473/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (2034921833/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (605210039/2000000000) := imul_nn (2034921833/10000000000) (605210039/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-538867299/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-424789641/2500000000) := imul_px (-538867299/2000000000) (-424789641/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (2846110417/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1636069723/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-10243535679/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-6578281593/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25982304063262481621/960000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (3932195331169842697/144000000000000000) := imul_nn (25982304063262481621/960000000000000000) (3932195331169842697/144000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (506503/262144) (569977/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (4205/2048) (31737/262144) (by norm_num) hx6
  have hc6r : (-5711798493/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3532800987/10000000000) := cos_encl2 _ (4205/2048) (isub (-5711798493/10000000000) (-3532800987/10000000000) (imul_py (-4639299561/10000000000) (-4605299919/10000000000) pt99.1 hd6.1 (by norm_num)) (imul_px (-268124733/2500000000) (268124733/2500000000) pt99.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (4116065203/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1884077029/2000000000) := sin_encl2 _ (4205/2048) (iadd (4116065203/5000000000) (1884077029/2000000000) (imul_nn (1758759341/2000000000) (4429359423/5000000000) pt99.2 hd6.1 (by norm_num)) (imul_nx (-561666299/10000000000) (561666299/10000000000) pt99.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-5711798493/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3532800987/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (4116065203/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1884077029/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-37278509/200000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-460760747/5000000000) := imul_px (-37278509/200000000) (-460760747/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1073664373/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3074144797/10000000000) := imul_nn (1073664373/5000000000) (3074144797/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (982184967/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2811378699/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-8096206933/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-876034199/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (28217643071437549879/960000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1779372672132810541/60000000000000000) := imul_nn (28217643071437549879/960000000000000000) (1779372672132810541/60000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2233799/524288) (2371641/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (8995/2048) (68921/524288) (by norm_num) hx7
  have hc7r : (-879242339/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1873593949/10000000000) := cos_encl2 _ (8995/2048) (isub (-879242339/2000000000) (-1873593949/10000000000) (imul_py (-3148504977/10000000000) (-3121300667/10000000000) pt100.1 hd7.1 (by norm_num)) (imul_nx (-623853359/5000000000) (623853359/5000000000) pt100.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-396212153/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4497756109/5000000000) := sin_encl2 _ (8995/2048) (iadd (-396212153/400000000) (-4497756109/5000000000) (imul_py (-9491412773/10000000000) (-940940327/1000000000) pt100.2 hd7.1 (by norm_num)) (imul_nx (-103472763/2500000000) (103472763/2500000000) pt100.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-879242339/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1873593949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-396212153/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4497756109/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-81427771/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-27210197/625000000) := imul_px (-81427771/625000000) (-27210197/625000000) hp7 hc7 (by norm_num)
  have hi7 : (-2935497623/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1045134289/5000000000) := imul_px (-2935497623/10000000000) (-1045134289/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (-320659369/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2593697123/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-2757926139/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-2797202687/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (30153981795885743401/960000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (22817712036862617371/720000000000000000) := imul_nn (30153981795885743401/960000000000000000) (22817712036862617371/720000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3291169/524288) (3438559/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (1643/256) (73695/524288) (by norm_num) hx8
  have hc8r : (9622530771/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (315568307/312500000) := cos_encl2 _ (1643/256) (isub (9622530771/10000000000) (315568307/312500000) (imul_nn (196228241/200000000) (1981860909/2000000000) pt101.1 hd8.1 (by norm_num)) (imul_px (-188881279/10000000000) (188881279/10000000000) pt101.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-62389797/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2736629447/10000000000) := sin_encl2 _ (1643/256) (iadd (-62389797/10000000000) (2736629447/10000000000) (imul_nn (1330482439/10000000000) (1343757211/10000000000) pt101.2 hd8.1 (by norm_num)) (imul_px (-348218059/2500000000) (348218059/2500000000) pt101.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (9622530771/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (315568307/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-62389797/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2736629447/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2022886647/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2753038669/10000000000) := imul_nn (2022886647/10000000000) (2753038669/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-17009147/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (746079229/10000000000) := imul_px (-17009147/10000000000) (746079229/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (851113639/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1588086583/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-11048713703/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-969665229/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7965488398984738321/240000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (24110145287120119003/720000000000000000) := imul_nn (7965488398984738321/240000000000000000) (24110145287120119003/720000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (1859499/1048576) (2170965/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (123/64) (155733/1048576) (by norm_num) hx9
  have hc9r : (-604212693/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-200658661/1000000000) := cos_encl2 _ (123/64) (isub (-604212693/1250000000) (-200658661/1000000000) (imul_py (-85977721/250000000) (-1700589657/5000000000) pt102.1 hd9.1 (by norm_num)) (imul_px (-21790511/156250000) (21790511/156250000) pt102.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (2193922491/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9900794419/10000000000) := sin_encl2 _ (123/64) (iadd (2193922491/2500000000) (9900794419/10000000000) (imul_nn (1857292293/2000000000) (4695011459/5000000000) pt102.2 hd9.1 (by norm_num)) (imul_nx (-510771501/10000000000) (510771501/10000000000) pt102.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-604212693/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-200658661/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (2193922491/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (9900794419/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-6121369/50000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-386167447/10000000000) := imul_px (-6121369/50000000) (-386167447/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (337776179/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (125383033/500000000) := imul_nn (337776179/2000000000) (125383033/500000000) hp9 hs9 (by norm_num)
  have hS9 : (238976739/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1888566367/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1169979101/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-468133097/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp104 rp105 h1 h2
  have hx10r : (3338978643349308811/96000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4211044370905575779/120000000000000000) := imul_nn (3338978643349308811/96000000000000000) (4211044370905575779/120000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (110261/32768) (120459/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (3605/1024) (5099/32768) (by norm_num) hx10
  have hc10r : (-9866282879/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4301281841/5000000000) := cos_encl2 _ (3605/1024) (isub (-9866282879/10000000000) (-4301281841/5000000000) (imul_py (-9290664789/10000000000) (-2294545443/2500000000) pt103.1 hd10.1 (by norm_num)) (imul_nx (-57561809/1000000000) (57561809/1000000000) pt103.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-5144840251/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-552157497/2500000000) := sin_encl2 _ (3605/1024) (iadd (-5144840251/10000000000) (-552157497/2500000000) (imul_py (-1849563989/5000000000) (-3654342261/10000000000) pt103.2 hd10.1 (by norm_num)) (imul_nx (-1445712273/10000000000) (1445712273/10000000000) pt103.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-9866282879/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4301281841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-5144840251/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-552157497/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-1169832811/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-764887381/5000000000) := imul_px (-1169832811/5000000000) (-764887381/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1220034537/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-392755757/10000000000) := imul_px (-1220034537/10000000000) (-392755757/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (-116357009/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3012245353/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-2115973469/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1366710621/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp107 rp108 h1 h2
  have hx11r : (17385939675417795217/480000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2923567203158479211/80000000000000000) := imul_nn (17385939675417795217/480000000000000000) (2923567203158479211/80000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2519087/524288) (2688977/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (2543/512) (84945/524288) (by norm_num) hx11
  have hc11r : (915644393/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2042385613/5000000000) := cos_encl2 _ (2543/512) (isub (915644393/10000000000) (2042385613/5000000000) (imul_nn (62092289/250000000) (2516724059/10000000000) pt106.1 hd11.1 (by norm_num)) (imul_nx (-1568047167/10000000000) (1568047167/10000000000) pt106.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (-2521470943/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4571669289/5000000000) := sin_encl2 _ (2543/512) (iadd (-2521470943/2500000000) (-4571669289/5000000000) (imul_py (-483906241/500000000) (-955109753/1000000000) pt106.2 hd11.1 (by norm_num)) (imul_px (-50969869/1250000000) (50969869/1250000000) pt106.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (915644393/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2042385613/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (-2521470943/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4571669289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (151593983/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (456317999/5000000000) := imul_nn (151593983/10000000000) (456317999/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (-35209823/156250000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-1513770109/10000000000) := imul_px (-35209823/156250000) (-1513770109/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-1710118161/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (433570419/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-12833296017/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-4247191351/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp110 rp111 h1 h2
  have hx12r : (36033631328562200563/960000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (27266880668133522889/720000000000000000) := imul_nn (36033631328562200563/960000000000000000) (27266880668133522889/720000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (802043/131072) (846085/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (3219/512) (22021/131072) (by norm_num) hx12
  have hc12r : (9852199819/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10006515697/10000000000) := cos_encl2 _ (3219/512) (isub (9852199819/10000000000) (10006515697/10000000000) (imul_nn (9858792507/10000000000) (9999923009/10000000000) pt109.1 hd12.1 (by norm_num)) (imul_px (-412043/625000000) (412043/625000000) pt109.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1641369267/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1719296613/10000000000) := sin_encl2 _ (3219/512) (iadd (-1641369267/10000000000) (1719296613/10000000000) (imul_nn (2417923/625000000) (19620289/5000000000) pt109.2 hd12.1 (by norm_num)) (imul_px (-336011207/2000000000) (336011207/2000000000) pt109.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (9852199819/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (10006515697/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1641369267/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1719296613/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (1528082533/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (423472177/2000000000) := imul_nn (1528082533/10000000000) (423472177/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-86827703/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (363800099/10000000000) := imul_px (-86827703/2500000000) (363800099/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-45508907/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (9054487589/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-13180606829/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-970847813/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_nx (-1697716423/5000000000) (68263361/10000000000) hM hS12 (by norm_num)
  have e2 := imul_px (-100438054677/5000000000) (-58659433901/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (4584247599/2500000000) (1270416531/500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (-46483637951/2500000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (-414785499/125000000) := iadd (-46483637951/2500000000) (-414785499/125000000) (iadd (-1021357711/50000000) (-2929558527/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2774273537/10000000000) (17249113249/1250000000) hT hS12 (by norm_num)
  have f2 := imul_nx (970847813/10000000000) (4942727561/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (-260483109/625000000) (1091400297/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-6041301143/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (141189787923/10000000000) := isub (-6041301143/5000000000) (141189787923/10000000000) (isub (-3858500549/5000000000) (137022058179/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-198502583/2500000000) (-382020633/10000000000) hM hr12 (by norm_num)
  have u2 := imul_px (-5293113251/10000000000) (1108882913/2000000000) hT hi12 (by norm_num)
  have hY := iadd (-6087123583/10000000000) (1290598483/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (23082005011/10000000000) (8067292011/2500000000) hT hr12 (by norm_num)
  have v2 := imul_nx (-68212519/5000000000) (26048311/2000000000) hM hi12 (by norm_num)
  have hYI := isub (44827663/19531250) (16202796541/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2325473167439/10000000000) (-1141617843967/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (37763020833/10000000000) (76201388889/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-246193296193/5000000000) (-69779451469/2000000000) hw hr12 (by norm_num)
  have g2 := imul_px (-1323278313/5000000000) (2772207283/10000000000) hwi hi12 (by norm_num)
  have hZ := iadd (-123758287253/2500000000) (-173062525031/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1442625313/2500000000) (8067292011/5000000000) hwi hr12 (by norm_num)
  have g4 := imul_nx (-42300368427/5000000000) (80766197407/10000000000) hw hi12 (by norm_num)
  have hZI := isub (-14999139231/2000000000) (25183830219/2500000000) g3 g4 (by norm_num)
  have hPR2 : (-47988369743/2500000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (-8135731077/2500000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-28806202273/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (26082691407/2000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8135731077/2500000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_neg (d := (8135731077/2500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 12 σ t (5/8) (3/4) (10973/720) (3550029/16777216) (8135731077/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (21557/1440) ≤ t) (h4 : t ≤ (14501/960)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21557/1440) ≤ t ∧ t ≤ (14501/960) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp113 rp114 h1 h2
  have hx2r : (830120765072814711/80000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (5025663632656326917/480000000000000000) := imul_nn (830120765072814711/80000000000000000) (5025663632656326917/480000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (67065/16384) (68599/16384) hx2r (by norm_num)
  have hd2 := dtrig _ (8479/2048) (767/16384) (by norm_num) hx2
  have hc2r : (-1452206463/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2507888717/5000000000) := cos_encl2 _ (8479/2048) (isub (-1452206463/2500000000) (-2507888717/5000000000) (imul_py (-2707634299/5000000000) (-169041709/312500000) pt112.1 hd2.1 (by norm_num)) (imul_nx (-196778627/5000000000) (196778627/5000000000) pt112.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-8660344677/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-81441123/100000000) := sin_encl2 _ (8479/2048) (iadd (-8660344677/10000000000) (-81441123/100000000) (imul_py (-8406834483/10000000000) (-4198811247/5000000000) pt112.2 hd2.1 (by norm_num)) (imul_nx (-126755097/5000000000) (126755097/5000000000) pt112.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1452206463/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2507888717/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-8660344677/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-81441123/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-690789889/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1367435587/5000000000) := imul_px (-690789889/2000000000) (-1367435587/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-5149473139/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1110151829/2500000000) := imul_px (-5149473139/10000000000) (-1110151829/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1309210111/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3632564413/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5149473139/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1110151829/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp116 rp117 h1 h2
  have hx3r : (11841392553399178073/720000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15930976797989154499/960000000000000000) := imul_nn (11841392553399178073/720000000000000000) (15930976797989154499/960000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1017067/262144) (1056021/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (4049/1024) (19477/262144) (by norm_num) hx3
  have hc3r : (-185405291/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-15795973/25000000) := cos_encl2 _ (4049/1024) (isub (-185405291/250000000) (-15795973/25000000) (imul_py (-6876790943/10000000000) (-6857809897/10000000000) pt115.1 hd3.1 (by norm_num)) (imul_nx (-539420697/10000000000) (539420697/10000000000) pt115.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-7771085537/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3364585463/5000000000) := sin_encl2 _ (4049/1024) (iadd (-7771085537/10000000000) (-3364585463/5000000000) (imul_py (-3630073909/5000000000) (-1448021729/2000000000) pt115.2 hd3.1 (by norm_num)) (imul_nx (-510937719/10000000000) (510937719/10000000000) pt115.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-185405291/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-15795973/25000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-7771085537/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3364585463/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1626714493/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-96646271/400000000) := imul_px (-1626714493/5000000000) (-96646271/400000000) hp3 hc3 (by norm_num)
  have hi3 : (-3409109147/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-160827501/625000000) := imul_px (-3409109147/10000000000) (-160827501/625000000) hp3 hs3 (by norm_num)
  have hS3 : (3292621569/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4848972051/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-4279291143/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-1753461833/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp119 rp120 h1 h2
  have hx4r : (4980724590440229601/240000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1005132726530621539/48000000000000000) := imul_nn (4980724590440229601/240000000000000000) (1005132726530621539/48000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (124743/65536) (137017/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (2045/1024) (6137/65536) (by norm_num) hx4
  have hc4r : (-4987444099/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-816012167/2500000000) := cos_encl2 _ (2045/1024) (isub (-4987444099/10000000000) (-816012167/2500000000) (imul_py (-1033702743/2500000000) (-823336359/2000000000) pt118.1 hd4.1 (by norm_num)) (imul_px (-852633127/10000000000) (852633127/10000000000) pt118.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4339004251/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4746161957/5000000000) := sin_encl2 _ (2045/1024) (iadd (4339004251/5000000000) (4746161957/5000000000) (imul_nn (4532602693/5000000000) (910512703/1000000000) pt118.2 hd4.1 (by norm_num)) (imul_nx (-96799221/2500000000) (96799221/2500000000) pt118.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4987444099/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-816012167/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4339004251/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4746161957/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-352665697/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-485203527/5000000000) := imul_px (-352665697/2000000000) (-485203527/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1289993123/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1678022331/5000000000) := imul_nn (1289993123/5000000000) (1678022331/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (382323271/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3878564997/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-149464901/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-365780267/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp122 rp123 h1 h2
  have hx5r : (11564884359440593673/480000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2333845916821978999/96000000000000000) := imul_nn (11564884359440593673/480000000000000000) (2333845916821978999/96000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2749227/524288) (2863317/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5481/1024) (57045/524288) (by norm_num) hx5
  have hc5r : (1013036253/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (273831141/400000000) := cos_encl2 _ (5481/1024) (isub (1013036253/2000000000) (273831141/400000000) (imul_nn (5937801641/10000000000) (5973158149/10000000000) pt121.1 hd5.1 (by norm_num)) (imul_nx (-109077547/1250000000) (109077547/1250000000) pt121.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4334984451/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3661340453/5000000000) := sin_encl2 _ (5481/1024) (iadd (-4334984451/5000000000) (-3661340453/5000000000) (imul_py (-1604012241/2000000000) (-7972588603/10000000000) pt121.2 hd5.1 (by norm_num)) (imul_px (-649907697/10000000000) (649907697/10000000000) pt121.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1013036253/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (273831141/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4334984451/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3661340453/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1238785127/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (511841543/2500000000) := imul_nn (1238785127/10000000000) (511841543/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-648231643/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-895449513/5000000000) := imul_px (-648231643/2500000000) (-895449513/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (2768078211/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5925931169/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-2142880653/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-21283991/39062500) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp125 rp126 h1 h2
  have hx6r : (38624958878129047397/1440000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5196460812657786289/192000000000000000) := imul_nn (38624958878129047397/1440000000000000000) (5196460812657786289/192000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (1771995/1048576) (2026021/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3709/2048) (127013/1048576) (by norm_num) hx6
  have hc6r : (-888962391/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-592693669/5000000000) := cos_encl2 _ (3709/2048) (isub (-888962391/2500000000) (-592693669/5000000000) (imul_py (-1189673019/5000000000) (-147618179/625000000) pt124.1 hd6.1 (by norm_num)) (imul_px (-588251763/5000000000) (588251763/5000000000) pt124.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (4676674753/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (500050983/500000000) := sin_encl2 _ (3709/2048) (iadd (4676674753/5000000000) (500050983/500000000) (imul_nn (4820778699/5000000000) (1214101471/1250000000) pt124.2 hd6.1 (by norm_num)) (imul_nx (-72051973/2500000000) (72051973/2500000000) pt124.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-888962391/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-592693669/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (4676674753/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (500050983/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-927534713/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-247159651/10000000000) := imul_px (-927534713/10000000000) (-247159651/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (390044761/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2608741661/10000000000) := imul_nn (390044761/2000000000) (2608741661/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (920271749/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2839385759/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-6621298807/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-567992007/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp128 rp129 h1 h2
  have hx7r : (41947985083165248103/1440000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2351470255955334517/80000000000000000) := imul_nn (41947985083165248103/1440000000000000000) (2351470255955334517/80000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2095999/524288) (2233985/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (8457/2048) (68993/524288) (by norm_num) hx7
  have hc7r : (-1650957493/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4359027401/10000000000) := cos_encl2 _ (8457/2048) (isub (-1650957493/2500000000) (-4359027401/10000000000) (imul_py (-550526221/1000000000) (-5457595163/10000000000) pt127.1 hd7.1 (by norm_num)) (imul_nx (-549283881/5000000000) (549283881/5000000000) pt127.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-2268159143/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-471964911/625000000) := sin_encl2 _ (8457/2048) (iadd (-2268159143/2500000000) (-471964911/625000000) (imul_py (-333927149/400000000) (-8275896423/10000000000) pt127.2 hd7.1 (by norm_num)) (imul_nx (-724457847/10000000000) (724457847/10000000000) pt127.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1650957493/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4359027401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-2268159143/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-471964911/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-47953759/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-99274681/1250000000) := imul_px (-47953759/312500000) (-99274681/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (-210819251/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1375842061/10000000000) := imul_px (-210819251/1000000000) (-1375842061/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (30602321/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (488457407/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-8729491317/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-263487631/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2719667/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 8 (by norm_num) rp131 rp132 h1 h2
  have hx8r : (44826521313972068857/1440000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (30153981795912222227/960000000000000000) := imul_nn (44826521313972068857/1440000000000000000) (30153981795912222227/960000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3144025/524288) (3291303/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (12569/2048) (73639/524288) (by norm_num) hx8
  have hc8r : (9591744797/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10097947511/10000000000) := cos_encl2 _ (12569/2048) (isub (9591744797/10000000000) (10097947511/10000000000) (imul_nn (4898025759/5000000000) (989364079/1000000000) pt130.1 hd8.1 (by norm_num)) (imul_nx (-204306721/10000000000) (204306721/10000000000) pt130.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1422108727/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2025679/400000000) := sin_encl2 _ (12569/2048) (iadd (-1422108727/5000000000) (-2025679/400000000) (imul_py (-1454603703/10000000000) (-720127863/5000000000) pt130.2 hd8.1 (by norm_num)) (imul_px (-1389613751/10000000000) (1389613751/10000000000) pt130.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (9591744797/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (10097947511/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1422108727/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2025679/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (388716933/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2122833653/10000000000) := imul_nn (388716933/2500000000) (2122833653/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-597923541/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-4104653/5000000000) := imul_px (-597923541/10000000000) (-4104653/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (930445471/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7007407723/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4663707429/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2112005701/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1751851931/10000000000) (-232611367/10000000000) hM hS8 (by norm_num)
  have e2 := imul_px (-70446272321/5000000000) (-15808509339/2500000000) hT hI8 (by norm_num)
  have e3 := icmul (388716933/312500000) (2122833653/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (-130205454717/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (-46483979499/10000000000) := iadd (-130205454717/10000000000) (-46483979499/10000000000) (iadd (-142644396573/10000000000) (-63466648723/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13928897929/5000000000) (105848353533/10000000000) hT hS8 (by norm_num)
  have f2 := imul_nx (21120057/400000000) (466370743/2000000000) hM hI8 (by norm_num)
  have f3 := icmul (-597923541/1250000000) (-4104653/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (25591616591/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (27525935109/2500000000) := isub (25591616591/10000000000) (27525935109/2500000000) (isub (25525942143/10000000000) (26330088027/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-265354207/5000000000) (-97179233/5000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-1806351931/2000000000) (-122894451/10000000000) hT hi8 (by norm_num)
  have hY := iadd (-9562468069/10000000000) (-317252917/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (23276585901/10000000000) (16032922293/5000000000) hT hr8 (by norm_num)
  have v2 := imul_nx (1026163/10000000000) (74740443/5000000000) hM hi8 (by norm_num)
  have hYI := isub (4625421003/2000000000) (32064818423/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-7/32) (-3/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-456772137587/2000000000) (-1120994041763/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (18712673611/2500000000) (14501/1280) hT h2s (by norm_num)
  have g1 := imul_py (-60603204089/1250000000) (-17429974633/500000000) hw hr8 (by norm_num)
  have g2 := imul_px (-6773819741/10000000000) (-2457889/400000000) hwi hi8 (by norm_num)
  have hZ := iadd (-491599452453/10000000000) (-69732187977/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (232765859/200000000) (300617293/125000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (920258311/5000000000) (136557406969/10000000000) hw hi8 (by norm_num)
  have hZI := isub (-124919114019/10000000000) (11104433409/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-135167655889/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (-22667315127/5000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8257966607/10000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (24692882573/2500000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (22667315127/5000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_neg (d := (22667315127/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (8257966607/10000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (3/4) (7/8) (14501/960) (1763489/8388608) (22667315127/5000000000) (8257966607/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (21557/1440) ≤ t) (h4 : t ≤ (14501/960)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21557/1440) ≤ t ∧ t ≤ (14501/960) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp133 rp134 h1 h2
  have hx2r : (830120765072814711/80000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (5025663632656326917/480000000000000000) := imul_nn (830120765072814711/80000000000000000) (5025663632656326917/480000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (67065/16384) (68599/16384) hx2r (by norm_num)
  have hd2 := dtrig _ (8479/2048) (767/16384) (by norm_num) hx2
  have hc2r : (-1452206463/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2507888717/5000000000) := cos_encl2 _ (8479/2048) (isub (-1452206463/2500000000) (-2507888717/5000000000) (imul_py (-2707634299/5000000000) (-169041709/312500000) pt112.1 hd2.1 (by norm_num)) (imul_nx (-196778627/5000000000) (196778627/5000000000) pt112.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-8660344677/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-81441123/100000000) := sin_encl2 _ (8479/2048) (iadd (-8660344677/10000000000) (-81441123/100000000) (imul_py (-8406834483/10000000000) (-4198811247/5000000000) pt112.2 hd2.1 (by norm_num)) (imul_nx (-126755097/5000000000) (126755097/5000000000) pt112.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1452206463/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2507888717/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-8660344677/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-81441123/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1583642743/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2507888119/10000000000) := imul_px (-1583642743/5000000000) (-2507888119/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1180521877/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4072055179/10000000000) := imul_px (-1180521877/2500000000) (-4072055179/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3416357257/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7492111881/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1180521877/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4072055179/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp135 rp136 h1 h2
  have hx3r : (11841392553399178073/720000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15930976797989154499/960000000000000000) := imul_nn (11841392553399178073/720000000000000000) (15930976797989154499/960000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1017067/262144) (1056021/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (4049/1024) (19477/262144) (by norm_num) hx3
  have hc3r : (-185405291/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-15795973/25000000) := cos_encl2 _ (4049/1024) (isub (-185405291/250000000) (-15795973/25000000) (imul_py (-6876790943/10000000000) (-6857809897/10000000000) pt115.1 hd3.1 (by norm_num)) (imul_nx (-539420697/10000000000) (539420697/10000000000) pt115.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-7771085537/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3364585463/5000000000) := sin_encl2 _ (4049/1024) (iadd (-7771085537/10000000000) (-3364585463/5000000000) (imul_py (-3630073909/5000000000) (-1448021729/2000000000) pt115.2 hd3.1 (by norm_num)) (imul_nx (-510937719/10000000000) (510937719/10000000000) pt115.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-185405291/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-15795973/25000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-7771085537/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3364585463/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-354495889/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1053064427/5000000000) := imul_px (-354495889/1250000000) (-1053064427/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2971671263/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2243056039/10000000000) := imul_px (-2971671263/10000000000) (-2243056039/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1998373701/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5385983027/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-7693758771/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-3157555609/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp137 rp138 h1 h2
  have hx4r : (4980724590440229601/240000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1005132726530621539/48000000000000000) := imul_nn (4980724590440229601/240000000000000000) (1005132726530621539/48000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (124743/65536) (137017/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (2045/1024) (6137/65536) (by norm_num) hx4
  have hc4r : (-4987444099/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-816012167/2500000000) := cos_encl2 _ (2045/1024) (isub (-4987444099/10000000000) (-816012167/2500000000) (imul_py (-1033702743/2500000000) (-823336359/2000000000) pt118.1 hd4.1 (by norm_num)) (imul_px (-852633127/10000000000) (852633127/10000000000) pt118.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4339004251/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4746161957/5000000000) := sin_encl2 _ (2045/1024) (iadd (4339004251/5000000000) (4746161957/5000000000) (imul_nn (4532602693/5000000000) (910512703/1000000000) pt118.2 hd4.1 (by norm_num)) (imul_nx (-96799221/2500000000) (96799221/2500000000) pt118.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4987444099/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-816012167/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4339004251/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4746161957/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1482776847/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-816011777/10000000000) := imul_px (-1482776847/10000000000) (-816011777/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2169501091/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (352760799/1250000000) := imul_nn (2169501091/10000000000) (352760799/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (502794111/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3655977/8000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-69053221/125000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1746512413/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp139 rp140 h1 h2
  have hx5r : (11564884359440593673/480000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2333845916821978999/96000000000000000) := imul_nn (11564884359440593673/480000000000000000) (2333845916821978999/96000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2749227/524288) (2863317/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5481/1024) (57045/524288) (by norm_num) hx5
  have hc5r : (1013036253/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (273831141/400000000) := cos_encl2 _ (5481/1024) (isub (1013036253/2000000000) (273831141/400000000) (imul_nn (5937801641/10000000000) (5973158149/10000000000) pt121.1 hd5.1 (by norm_num)) (imul_nx (-109077547/1250000000) (109077547/1250000000) pt121.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4334984451/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3661340453/5000000000) := sin_encl2 _ (5481/1024) (iadd (-4334984451/5000000000) (-3661340453/5000000000) (imul_py (-1604012241/2000000000) (-7972588603/10000000000) pt121.2 hd5.1 (by norm_num)) (imul_px (-649907697/10000000000) (649907697/10000000000) pt121.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1013036253/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (273831141/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4334984451/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3661340453/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (253258897/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1674265641/10000000000) := imul_nn (253258897/2500000000) (1674265641/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2120406173/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-73226761/500000000) := imul_px (-2120406173/10000000000) (-73226761/500000000) hp5 hs5 (by norm_num)
  have hS5 : (3527006143/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (6244236891/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7644663853/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-2478780023/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp141 rp142 h1 h2
  have hx6r : (38624958878129047397/1440000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5196460812657786289/192000000000000000) := imul_nn (38624958878129047397/1440000000000000000) (5196460812657786289/192000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (1771995/1048576) (2026021/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3709/2048) (127013/1048576) (by norm_num) hx6
  have hc6r : (-888962391/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-592693669/5000000000) := cos_encl2 _ (3709/2048) (isub (-888962391/2500000000) (-592693669/5000000000) (imul_py (-1189673019/5000000000) (-147618179/625000000) pt124.1 hd6.1 (by norm_num)) (imul_px (-588251763/5000000000) (588251763/5000000000) pt124.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (4676674753/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (500050983/500000000) := sin_encl2 _ (3709/2048) (iadd (4676674753/5000000000) (500050983/500000000) (imul_nn (4820778699/5000000000) (1214101471/1250000000) pt124.2 hd6.1 (by norm_num)) (imul_nx (-72051973/2500000000) (72051973/2500000000) pt124.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-888962391/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-592693669/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (4676674753/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (500050983/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-185353717/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-197564367/10000000000) := imul_px (-185353717/2500000000) (-197564367/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1558890097/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1042634753/5000000000) := imul_nn (1558890097/10000000000) (1042634753/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (111423651/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1511668131/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1521443439/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-143614527/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-377917033/5000000000) (0) hM hS6 (by norm_num)
  have e2 := imul_px (-45963440227/5000000000) (-42998588313/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-556061151/1250000000) (-592693101/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (-6070700233/625000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (-8836794903/2000000000) := iadd (-6070700233/625000000) (-8836794903/2000000000) (iadd (-2317067863/250000000) (-42998588313/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20850344137/5000000000) (91336248199/10000000000) hT hS6 (by norm_num)
  have f2 := imul_nx (0) (19018043/250000000) hM hI6 (by norm_num)
  have f3 := icmul (4676670291/5000000000) (3127904259/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (14214174759/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (81982907617/10000000000) := isub (14214174759/5000000000) (81982907617/10000000000) (isub (20469983277/5000000000) (91336248199/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (92676859/10000000000) hM hr6 (by norm_num)
  have u2 := imul_nn (1458550079/625000000) (393730379/125000000) hT hi6 (by norm_num)
  have hY := iadd (1458550079/625000000) (31591107179/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-11199226043/10000000000) (-2957566013/10000000000) hT hr6 (by norm_num)
  have v2 := imul_py (-260658689/10000000000) (0) hM hi6 (by norm_num)
  have hYI := isub (-11199226043/10000000000) (-674226831/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-456584637587/2000000000) (-1120525291763/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (56138020833/5000000000) (75526041667/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (22137586997/5000000000) (42314829851/2500000000) hw hr6 (by norm_num)
  have g2 := imul_nn (4375650237/2500000000) (393730379/125000000) hwi hi6 (by norm_num)
  have hZ := iadd (30888887471/5000000000) (50189437431/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-11199226043/10000000000) (-221817451/1000000000) hwi hr6 (by norm_num)
  have g4 := imul_py (-95210202167/2000000000) (-349355156153/10000000000) hw hi6 (by norm_num)
  have hZI := isub (33815593011/1000000000) (18953313453/400000000) g3 g4 (by norm_num)
  have hPR2 : (-112068732667/10000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (-53064073067/10000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (861835333/250000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (18832706451/2000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (53064073067/10000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_neg (d := (53064073067/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (861835333/250000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (7/8) (1) (14501/960) (3498145/16777216) (53064073067/10000000000) (861835333/250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (14501/960) ≤ t) (h4 : t ≤ (10973/720)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14501/960) ≤ t ∧ t ≤ (10973/720) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp113 rp114 h1 h2
  have hx2r : (1675221210881043669/160000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3802952006147015741/360000000000000000) := imul_nn (1675221210881043669/160000000000000000) (3802952006147015741/360000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4390331/1048576) (4488773/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8671/2048) (49221/1048576) (by norm_num) hx2
  have hc2r : (-5021188449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1045685529/2500000000) := cos_encl2 _ (8671/2048) (isub (-5021188449/10000000000) (-1045685529/2500000000) (imul_py (-2302250859/5000000000) (-4599428847/10000000000) pt95.1 hd2.1 (by norm_num)) (imul_nx (-416686731/10000000000) (416686731/10000000000) pt95.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2273248633/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67585443/78125000) := sin_encl2 _ (8671/2048) (iadd (-2273248633/2500000000) (-67585443/78125000) (imul_py (-8876855521/10000000000) (-1773415143/2000000000) pt95.2 hd2.1 (by norm_num)) (imul_nx (-216139011/10000000000) (216139011/10000000000) pt95.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-5021188449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1045685529/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2273248633/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-67585443/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1492808659/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-228065559/1000000000) := imul_px (-1492808659/5000000000) (-228065559/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-5406728351/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2358477597/5000000000) := imul_px (-5406728351/10000000000) (-2358477597/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3507191341/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (771934441/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5406728351/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2358477597/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp116 rp117 h1 h2
  have hx3r : (7965488398981374089/480000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12055072643564926027/720000000000000000) := imul_nn (7965488398981374089/480000000000000000) (12055072643564926027/720000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (4223967/1048576) (4379681/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4201/1024) (77857/1048576) (by norm_num) hx3
  have hc3r : (-6336098691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2551501059/5000000000) := cos_encl2 _ (4201/1024) (isub (-6336098691/10000000000) (-2551501059/5000000000) (imul_py (-715930549/1250000000) (-5711656417/10000000000) pt96.1 hd3.1 (by norm_num)) (imul_nx (-608654299/10000000000) (608654299/10000000000) pt96.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-269456371/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1937369871/2500000000) := sin_encl2 _ (4201/1024) (iadd (-269456371/312500000) (-1937369871/2500000000) (imul_py (-4098669929/5000000000) (-4087371749/5000000000) pt96.2 hd3.1 (by norm_num)) (imul_nx (-212632007/5000000000) (212632007/5000000000) pt96.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6336098691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2551501059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-269456371/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1937369871/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2779592619/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-975695921/5000000000) := imul_px (-2779592619/10000000000) (-975695921/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-3782663/10000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-118536271/400000000) := imul_px (-3782663/10000000) (-118536271/400000000) hp3 hs3 (by norm_num)
  have hS3 : (4234790063/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (720994071/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-9189391351/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-7680361969/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp119 rp120 h1 h2
  have hx4r : (3350442421764334993/160000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (760590401228915947/36000000000000000) := imul_nn (3350442421764334993/160000000000000000) (760590401228915947/36000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (2192265/1048576) (2389111/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (2237/1024) (98423/1048576) (by norm_num) hx4
  have hc4r : (-6526882547/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2483439899/5000000000) := cos_encl2 _ (2237/1024) (isub (-6526882547/10000000000) (-2483439899/5000000000) (imul_py (-575956713/1000000000) (-1146839043/2000000000) pt97.1 hd4.1 (by norm_num)) (imul_px (-767315417/10000000000) (767315417/10000000000) pt97.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1519635483/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8715414979/10000000000) := sin_encl2 _ (2237/1024) (iadd (1519635483/2000000000) (8715414979/10000000000) (imul_nn (8138790471/10000000000) (8174801923/10000000000) pt97.2 hd4.1 (by norm_num)) (imul_nx (-8447079/156250000) (8447079/156250000) pt97.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-6526882547/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2483439899/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1519635483/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8715414979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-576900597/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1476661559/10000000000) := imul_px (-576900597/2500000000) (-1476661559/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1129475341/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3081365763/10000000000) := imul_nn (1129475341/5000000000) (3081365763/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (77087507/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4291291009/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-6930440669/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2299498103/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp122 rp123 h1 h2
  have hx5r : (7779486389397784889/320000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1766036221314914527/72000000000000000) := imul_nn (7779486389397784889/320000000000000000) (1766036221314914527/72000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (5726189/1048576) (5954579/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (11407/2048) (114195/1048576) (by norm_num) hx5
  have hc5r : (680417517/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1034289707/1250000000) := cos_encl2 _ (11407/2048) (isub (680417517/1000000000) (1034289707/1250000000) (imul_nn (751682557/1000000000) (945208407/1250000000) pt98.1 hd5.1 (by norm_num)) (imul_nx (-890813/12500000) (890813/12500000) pt98.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-7367292209/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1136296473/2000000000) := sin_encl2 _ (11407/2048) (iadd (-7367292209/10000000000) (-1136296473/2000000000) (imul_py (-6543790057/10000000000) (-6504984517/10000000000) pt98.2 hd5.1 (by norm_num)) (imul_px (-102937769/1250000000) (102937769/1250000000) pt98.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (680417517/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1034289707/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-7367292209/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1136296473/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1664088719/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2474599201/10000000000) := imul_nn (1664088719/10000000000) (2474599201/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-275416901/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-694756563/5000000000) := imul_px (-275416901/1250000000) (-694756563/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1795638197/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (676589021/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-9133775877/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1497127333/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp125 rp126 h1 h2
  have hx6r : (25982304063262481621/960000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (3932195331169842697/144000000000000000) := imul_nn (25982304063262481621/960000000000000000) (3932195331169842697/144000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (506503/262144) (569977/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (4205/2048) (31737/262144) (by norm_num) hx6
  have hc6r : (-5711798493/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3532800987/10000000000) := cos_encl2 _ (4205/2048) (isub (-5711798493/10000000000) (-3532800987/10000000000) (imul_py (-4639299561/10000000000) (-4605299919/10000000000) pt99.1 hd6.1 (by norm_num)) (imul_px (-268124733/2500000000) (268124733/2500000000) pt99.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (4116065203/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1884077029/2000000000) := sin_encl2 _ (4205/2048) (iadd (4116065203/5000000000) (1884077029/2000000000) (imul_nn (1758759341/2000000000) (4429359423/5000000000) pt99.2 hd6.1 (by norm_num)) (imul_nx (-561666299/10000000000) (561666299/10000000000) pt99.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-5711798493/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3532800987/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (4116065203/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1884077029/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1489908749/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-368304027/5000000000) := imul_px (-1489908749/10000000000) (-368304027/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1716443577/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (30716057/125000000) := imul_nn (1716443577/10000000000) (30716057/125000000) hp6 hs6 (by norm_num)
  have hS6 : (420273529/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1507320539/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-74173323/100000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-882806193/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1528371/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (974623/4194304) := rpow_mid 7 (by norm_num) rp128 rp129 h1 h2
  have hx7r : (28217643071437549879/960000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1779372672132810541/60000000000000000) := imul_nn (28217643071437549879/960000000000000000) (1779372672132810541/60000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2233799/524288) (2371641/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (8995/2048) (68921/524288) (by norm_num) hx7
  have hc7r : (-879242339/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1873593949/10000000000) := cos_encl2 _ (8995/2048) (isub (-879242339/2000000000) (-1873593949/10000000000) (imul_py (-3148504977/10000000000) (-3121300667/10000000000) pt100.1 hd7.1 (by norm_num)) (imul_nx (-623853359/5000000000) (623853359/5000000000) pt100.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-396212153/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4497756109/5000000000) := sin_encl2 _ (8995/2048) (iadd (-396212153/400000000) (-4497756109/5000000000) (imul_py (-9491412773/10000000000) (-940940327/1000000000) pt100.2 hd7.1 (by norm_num)) (imul_nx (-103472763/2500000000) (103472763/2500000000) pt100.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-879242339/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1873593949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-396212153/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4497756109/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-510769967/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-170680681/5000000000) := imul_px (-510769967/5000000000) (-170680681/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1150838963/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1638946533/10000000000) := imul_px (-1150838963/5000000000) (-1638946533/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1079827711/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2843960397/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-4859505113/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1034034261/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1421980199/10000000000) (-134978463/10000000000) hM hS7 (by norm_num)
  have e2 := imul_px (-14812041557/1000000000) (-78096514681/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-3575389769/5000000000) (-1194764767/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (-156693175307/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (-40310511339/5000000000) := iadd (-156693175307/10000000000) (-40310511339/5000000000) (iadd (-149542395769/10000000000) (-9778936643/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8155511269/5000000000) (86685492879/10000000000) hT hS7 (by norm_num)
  have f2 := imul_nx (646271413/10000000000) (2429752557/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (-8055872741/5000000000) (-11472625731/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (792309241/312500000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (25537741737/2500000000) := isub (792309241/312500000) (25537741737/2500000000) (isub (13881269981/10000000000) (43019610733/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (4267017/1000000000) (31923123/1250000000) hM hr7 (by norm_num)
  have u2 := imul_px (-8769552737/2500000000) (-6189157207/2500000000) hT hi7 (by norm_num)
  have hY := iadd (-17517770389/5000000000) (-6125310961/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3892138089/2500000000) (-5156334489/10000000000) hT hr7 (by norm_num)
  have v2 := imul_nx (51217079/2500000000) (287709741/5000000000) hM hi7 (by norm_num)
  have hYI := isub (-8071985919/5000000000) (-1072240561/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-7/32) (-3/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2324848167439/10000000000) (-1141305343967/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (37763020833/5000000000) (57151041667/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (38959754667/5000000000) (237492524353/10000000000) hw hr7 (by norm_num)
  have g2 := imul_px (-26308658211/10000000000) (-12378314413/10000000000) hwi hi7 (by norm_num)
  have hZ := iadd (51610851123/10000000000) (11255710497/500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-11676414267/10000000000) (-644541811/2500000000) hwi hr7 (by norm_num)
  have g4 := imul_nx (374107687317/10000000000) (53510517083/1000000000) hw hi7 (by norm_num)
  have hZI := isub (-546781585097/10000000000) (-376685854561/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-143828138491/10000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (-30211660609/5000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (21525192529/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (6608662341/625000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (30211660609/5000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_neg (d := (30211660609/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (21525192529/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (3/4) (7/8) (10973/720) (974623/4194304) (30211660609/5000000000) (21525192529/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

end RB2_H1_c5
end EM

#print axioms EM.RB2_H1_c5.tile0
#print axioms EM.RB2_H1_c5.tile1
#print axioms EM.RB2_H1_c5.tile2
#print axioms EM.RB2_H1_c5.tile3
#print axioms EM.RB2_H1_c5.tile4
#print axioms EM.RB2_H1_c5.tile5
#print axioms EM.RB2_H1_c5.tile6
#print axioms EM.RB2_H1_c5.tile7
