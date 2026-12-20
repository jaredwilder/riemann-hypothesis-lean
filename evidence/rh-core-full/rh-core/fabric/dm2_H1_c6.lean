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
namespace RB2_H1_c6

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

theorem pt0 : ((-2302250859/5000000000) ≤ Real.cos (8671/2048) ∧ Real.cos (8671/2048) ≤ (-4604501717/10000000000)) ∧ ((-8876855521/10000000000) ≤ Real.sin (8671/2048) ∧ Real.sin (8671/2048) ≤ (-55480347/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 8 8 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 7 8 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-715930549/1250000000) ≤ Real.cos (4201/1024) ∧ Real.cos (4201/1024) ≤ (-5727444391/10000000000)) ∧ ((-4098669929/5000000000) ≤ Real.sin (4201/1024) ∧ Real.sin (4201/1024) ≤ (-8197339857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 8 8 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (6415625/16777216) :=
  rpow_hi 3 (by norm_num) (7/8) 7 8 (6415625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-575956713/1000000000) ≤ Real.cos (2237/1024) ∧ Real.cos (2237/1024) ≤ (-5759567129/10000000000)) ∧ ((4087400961/5000000000) ≤ Real.sin (2237/1024) ∧ Real.sin (2237/1024) ≤ (8174801923/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 8 8 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (4987899/16777216) :=
  rpow_hi 4 (by norm_num) (7/8) 7 8 (4987899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((1512333451/2000000000) ≤ Real.cos (11407/2048) ∧ Real.cos (11407/2048) ≤ (945208407/1250000000)) ∧ ((-6543790057/10000000000) ≤ Real.sin (11407/2048) ∧ Real.sin (11407/2048) ≤ (-817973757/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 8 8 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1025797/4194304) :=
  rpow_hi 5 (by norm_num) (7/8) 7 8 (1025797/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-793896937/2000000000) ≤ Real.cos (8815/2048) ∧ Real.cos (8815/2048) ≤ (-992371171/2500000000)) ∧ ((-9178408977/10000000000) ≤ Real.sin (8815/2048) ∧ Real.sin (8815/2048) ≤ (-573650561/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 5 8 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 4 8 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-956255533/2000000000) ≤ Real.cos (4315/1024) ∧ Real.cos (4315/1024) ≤ (-149414927/312500000)) ∧ ((-8782902931/10000000000) ≤ Real.sin (4315/1024) ∧ Real.sin (4315/1024) ≤ (-878290293/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 5 8 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 4 8 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-6844949593/10000000000) ≤ Real.cos (4761/2048) ∧ Real.cos (4761/2048) ≤ (-855618699/1250000000)) ∧ ((911271991/1250000000) ≤ Real.sin (4761/2048) ∧ Real.sin (4761/2048) ≤ (7290175929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 5 8 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 4 8 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((8523806719/10000000000) ≤ Real.cos (11741/2048) ∧ Real.cos (11741/2048) ≤ (1664806/1953125)) ∧ ((-5229217821/10000000000) ≤ Real.sin (11741/2048) ∧ Real.sin (11741/2048) ≤ (-261460891/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 5 8 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 4 8 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-6163246351/10000000000) ≤ Real.cos (4577/2048) ∧ Real.cos (4577/2048) ≤ (-123264927/200000000)) ∧ ((7874921867/10000000000) ≤ Real.sin (4577/2048) ∧ Real.sin (4577/2048) ≤ (1968730467/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 5 8 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 4 8 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-245446697/2000000000) ≤ Real.cos (9399/2048) ∧ Real.cos (9399/2048) ≤ (-306808371/2500000000)) ∧ ((-9924409201/10000000000) ≤ Real.sin (9399/2048) ∧ Real.sin (9399/2048) ≤ (-24811023/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 5 8 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 4 8 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((4704187127/5000000000) ≤ Real.cos (177/512) ∧ Real.cos (177/512) ≤ (1881674851/2000000000)) ∧ ((423572859/1250000000) ≤ Real.sin (177/512) ∧ Real.sin (177/512) ≤ (3388582873/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 5 8 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 4 8 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-5427727131/10000000000) ≤ Real.cos (549/256) ∧ Real.cos (549/256) ≤ (-542772713/1000000000)) ∧ ((4199398117/5000000000) ≤ Real.sin (549/256) ∧ Real.sin (549/256) ≤ (1679759247/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 5 8 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 4 8 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-8183204413/10000000000) ≤ Real.cos (961/256) ∧ Real.cos (961/256) ≤ (-2045801103/2500000000)) ∧ ((-28738113/50000000) ≤ Real.sin (961/256) ∧ Real.sin (961/256) ≤ (-5747622599/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 5 8 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 4 8 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-3539611219/10000000000) ≤ Real.cos (4455/1024) ∧ Real.cos (4455/1024) ≤ (-1769805609/5000000000)) ∧ ((-2338150343/2500000000) ≤ Real.sin (4455/1024) ∧ Real.sin (4455/1024) ≤ (-9352601371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-1029214317/2500000000) ≤ Real.cos (4391/1024) ∧ Real.cos (4391/1024) ≤ (-4116857267/10000000000)) ∧ ((-142394669/156250000) ≤ Real.sin (4391/1024) ∧ Real.sin (4391/1024) ≤ (-1822651763/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((-7497344553/10000000000) ≤ Real.cos (4953/2048) ∧ Real.cos (4953/2048) ≤ (-937168069/1250000000)) ∧ ((6617388053/10000000000) ≤ Real.sin (4953/2048) ∧ Real.sin (4953/2048) ≤ (3308694027/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((565099627/625000000) ≤ Real.cos (2991/512) ∧ Real.cos (2991/512) ≤ (9041594033/10000000000)) ∧ ((-854390481/2000000000) ≤ Real.sin (2991/512) ∧ Real.sin (2991/512) ≤ (-1067988101/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-7065934193/10000000000) ≤ Real.cos (603/256) ∧ Real.cos (603/256) ≤ (-441620887/625000000)) ∧ ((7076197707/10000000000) ≤ Real.sin (603/256) ∧ Real.sin (603/256) ≤ (1769049427/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((10392561/1250000000) ≤ Real.cos (2417/512) ∧ Real.cos (2417/512) ≤ (83140489/10000000000)) ∧ ((-9999654377/10000000000) ≤ Real.sin (2417/512) ∧ Real.sin (2417/512) ≤ (-1249956797/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((8842830949/10000000000) ≤ Real.cos (995/2048) ∧ Real.cos (995/2048) ≤ (176856619/200000000)) ∧ ((1167377959/2500000000) ≤ Real.sin (995/2048) ∧ Real.sin (995/2048) ≤ (4669511837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-132203271/200000000) ≤ Real.cos (587/256) ∧ Real.cos (587/256) ≤ (-6610163549/10000000000)) ∧ ((937964367/1250000000) ≤ Real.sin (587/256) ∧ Real.sin (587/256) ≤ (7503714937/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-3757820607/10000000000) ≤ Real.cos (4431/1024) ∧ Real.cos (4431/1024) ≤ (-1878910303/5000000000)) ∧ ((-4633540339/5000000000) ≤ Real.sin (4431/1024) ∧ Real.sin (4431/1024) ≤ (-9267080677/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp48 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 6 8 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 5 8 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt50 : ((-4452132643/10000000000) ≤ Real.cos (4353/1024) ∧ Real.cos (4353/1024) ≤ (-2226066321/5000000000)) ∧ ((-4477122819/5000000000) ≤ Real.sin (4353/1024) ∧ Real.sin (4353/1024) ≤ (-8954245637/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 6 8 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 5 8 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt53 : ((-28716131/40000000) ≤ Real.cos (4857/2048) ∧ Real.cos (4857/2048) ≤ (-7179032749/10000000000)) ∧ ((1740357161/2500000000) ≤ Real.sin (4857/2048) ∧ Real.sin (4857/2048) ≤ (1392285729/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp54 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 6 8 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 5 8 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt56 : ((8796894051/10000000000) ≤ Real.cos (11853/2048) ∧ Real.cos (11853/2048) ≤ (2199223513/2500000000)) ∧ ((-4755486837/10000000000) ≤ Real.sin (11853/2048) ∧ Real.sin (11853/2048) ≤ (-1188871709/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 6 8 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 5 8 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((-828557931/1250000000) ≤ Real.cos (4701/2048) ∧ Real.cos (4701/2048) ≤ (-6628463447/10000000000)) ∧ ((1497510899/2000000000) ≤ Real.sin (4701/2048) ∧ Real.sin (4701/2048) ≤ (116993039/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 6 8 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 5 8 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt62 : ((-287859863/5000000000) ≤ Real.cos (9533/2048) ∧ Real.cos (9533/2048) ≤ (-23028789/400000000)) ∧ ((-1996682717/2000000000) ≤ Real.sin (9533/2048) ∧ Real.sin (9533/2048) ≤ (-623963349/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp63 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 6 8 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 5 8 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt65 : ((2286765897/2500000000) ≤ Real.cos (213/512) ∧ Real.cos (213/512) ≤ (9147063589/10000000000)) ∧ ((1010297843/2500000000) ≤ Real.sin (213/512) ∧ Real.sin (213/512) ≤ (4041191373/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp66 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 6 8 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 5 8 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt68 : ((-3097480539/10000000000) ≤ Real.cos (4503/1024) ∧ Real.cos (4503/1024) ≤ (-1548740269/5000000000)) ∧ ((-95081867/100000000) ≤ Real.sin (4503/1024) ∧ Real.sin (4503/1024) ≤ (-9508186699/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-3429769887/10000000000) ≤ Real.cos (4467/1024) ∧ Real.cos (4467/1024) ≤ (-1714884943/5000000000)) ∧ ((-9393438057/10000000000) ≤ Real.sin (4467/1024) ∧ Real.sin (4467/1024) ≤ (-1174179757/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-2020973283/2500000000) ≤ Real.cos (5145/2048) ∧ Real.cos (5145/2048) ≤ (-8083893131/10000000000)) ∧ ((5886482127/10000000000) ≤ Real.sin (5145/2048) ∧ Real.sin (5145/2048) ≤ (367905133/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((9452287211/10000000000) ≤ Real.cos (12187/2048) ∧ Real.cos (12187/2048) ≤ (2363071803/2500000000)) ∧ ((-816021847/2500000000) ≤ Real.sin (12187/2048) ∧ Real.sin (12187/2048) ≤ (-3264087387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-7868981783/10000000000) ≤ Real.cos (317/128) ∧ Real.cos (317/128) ≤ (-3934490891/5000000000)) ∧ ((96419197/156250000) ≤ Real.sin (317/128) ∧ Real.sin (317/128) ≤ (6170828609/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((348020541/2500000000) ≤ Real.cos (9937/2048) ∧ Real.cos (9937/2048) ≤ (278416433/2000000000)) ∧ ((-990263133/1000000000) ≤ Real.sin (9937/2048) ∧ Real.sin (9937/2048) ≤ (-9902631329/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((1012631467/1250000000) ≤ Real.cos (1283/2048) ∧ Real.cos (1283/2048) ≤ (8101051737/10000000000)) ∧ ((586284579/1000000000) ≤ Real.sin (1283/2048) ∧ Real.sin (1283/2048) ≤ (5862845791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-1324272559/5000000000) ≤ Real.cos (4551/1024) ∧ Real.cos (4551/1024) ≤ (-2648545117/10000000000)) ∧ ((-9642883841/10000000000) ≤ Real.sin (4551/1024) ∧ Real.sin (4551/1024) ≤ (-7533503/7812500)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-544759711/2000000000) ≤ Real.cos (4543/1024) ∧ Real.cos (4543/1024) ≤ (-1361899277/5000000000)) ∧ ((-9621898017/10000000000) ≤ Real.sin (4543/1024) ∧ Real.sin (4543/1024) ≤ (-300684313/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-8596950739/10000000000) ≤ Real.cos (667/256) ∧ Real.cos (667/256) ≤ (-4298475369/5000000000)) ∧ ((2554037881/5000000000) ≤ Real.sin (667/256) ∧ Real.sin (667/256) ≤ (5108075763/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((9749937799/10000000000) ≤ Real.cos (12409/2048) ∧ Real.cos (12409/2048) ≤ (48749689/50000000)) ∧ ((-2222321513/10000000000) ≤ Real.sin (12409/2048) ∧ Real.sin (12409/2048) ≤ (-277790189/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-8556781947/10000000000) ≤ Real.cos (665/256) ∧ Real.cos (665/256) ≤ (-4278390973/5000000000)) ∧ ((5175082871/10000000000) ≤ Real.sin (665/256) ∧ Real.sin (665/256) ≤ (646885359/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((133852093/500000000) ≤ Real.cos (5103/1024) ∧ Real.cos (5103/1024) ≤ (2677041861/10000000000)) ∧ ((-1927002303/2000000000) ≤ Real.sin (5103/1024) ∧ Real.sin (5103/1024) ≤ (-4817505757/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((719933489/1000000000) ≤ Real.cos (1571/2048) ∧ Real.cos (1571/2048) ≤ (7199334891/10000000000)) ∧ ((1388086123/2000000000) ≤ Real.sin (1571/2048) ∧ Real.sin (1571/2048) ≤ (867553827/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-1436901053/5000000000) ≤ Real.cos (4527/1024) ∧ Real.cos (4527/1024) ≤ (-574760421/2000000000)) ∧ ((-598635367/625000000) ≤ Real.sin (4527/1024) ∧ Real.sin (4527/1024) ≤ (-9578165871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-1539451983/5000000000) ≤ Real.cos (4505/1024) ∧ Real.cos (4505/1024) ≤ (-615780793/2000000000)) ∧ ((-9514218327/10000000000) ≤ Real.sin (4505/1024) ∧ Real.sin (4505/1024) ≤ (-4757109163/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-8348154201/10000000000) ≤ Real.cos (655/256) ∧ Real.cos (655/256) ≤ (-41740771/50000000)) ∧ ((1101059879/2000000000) ≤ Real.sin (655/256) ∧ Real.sin (655/256) ≤ (1376324849/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((4807615843/5000000000) ≤ Real.cos (6149/1024) ∧ Real.cos (6149/1024) ≤ (9615231687/10000000000)) ∧ ((-549447709/2000000000) ≤ Real.sin (6149/1024) ∧ Real.sin (6149/1024) ≤ (-171702409/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-4113979397/5000000000) ≤ Real.cos (1299/512) ∧ Real.cos (1299/512) ≤ (-8227958793/10000000000)) ∧ ((5683369959/10000000000) ≤ Real.sin (1299/512) ∧ Real.sin (1299/512) ≤ (142084249/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((2036567317/10000000000) ≤ Real.cos (10071/2048) ∧ Real.cos (10071/2048) ≤ (1018283659/5000000000)) ∧ ((-2447605891/2500000000) ≤ Real.sin (10071/2048) ∧ Real.sin (10071/2048) ≤ (-9790423563/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 7 8 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 6 8 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 7 8 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 6 8 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 7 8 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 6 8 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 7 8 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 6 8 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 7 8 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 6 8 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (14501/960) ≤ t) (h4 : t ≤ (10973/720)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14501/960) ≤ t ∧ t ≤ (10973/720) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1675221210881043669/160000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3802952006147015741/360000000000000000) := imul_nn (1675221210881043669/160000000000000000) (3802952006147015741/360000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4390331/1048576) (4488773/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (8671/2048) (49221/1048576) (by norm_num) hx2
  have hc2r : (-5021188449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1045685529/2500000000) := cos_encl2 _ (8671/2048) (isub (-5021188449/10000000000) (-1045685529/2500000000) (imul_py (-2302250859/5000000000) (-4599428847/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-416686731/10000000000) (416686731/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2273248633/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67585443/78125000) := sin_encl2 _ (8671/2048) (iadd (-2273248633/2500000000) (-67585443/78125000) (imul_py (-8876855521/10000000000) (-1773415143/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-216139011/10000000000) (216139011/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-5021188449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1045685529/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2273248633/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-67585443/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2737823047/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2091370559/10000000000) := imul_px (-2737823047/10000000000) (-2091370559/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-4957991569/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-108136683/250000000) := imul_px (-4957991569/10000000000) (-108136683/250000000) hp2 hs2 (by norm_num)
  have hS2 : (7262176953/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7908629441/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-4957991569/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-108136683/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7965488398981374089/480000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12055072643564926027/720000000000000000) := imul_nn (7965488398981374089/480000000000000000) (12055072643564926027/720000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (4223967/1048576) (4379681/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4201/1024) (77857/1048576) (by norm_num) hx3
  have hc3r : (-6336098691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2551501059/5000000000) := cos_encl2 _ (4201/1024) (isub (-6336098691/10000000000) (-2551501059/5000000000) (imul_py (-715930549/1250000000) (-5711656417/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-608654299/10000000000) (608654299/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-269456371/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1937369871/2500000000) := sin_encl2 _ (4201/1024) (iadd (-269456371/312500000) (-1937369871/2500000000) (imul_py (-4098669929/5000000000) (-4087371749/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-212632007/5000000000) (212632007/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6336098691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2551501059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-269456371/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1937369871/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2422930787/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-425249999/2500000000) := imul_px (-2422930787/10000000000) (-425249999/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-3297292767/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2066527/8000000) := imul_px (-3297292767/10000000000) (-2066527/8000000) hp3 hs3 (by norm_num)
  have hS3 : (2419623083/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1241525889/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-515955271/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-690862607/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (3350442421764334993/160000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (760590401228915947/36000000000000000) := imul_nn (3350442421764334993/160000000000000000) (760590401228915947/36000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (2192265/1048576) (2389111/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (2237/1024) (98423/1048576) (by norm_num) hx4
  have hc4r : (-6526882547/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2483439899/5000000000) := cos_encl2 _ (2237/1024) (isub (-6526882547/10000000000) (-2483439899/5000000000) (imul_py (-575956713/1000000000) (-1146839043/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-767315417/10000000000) (767315417/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1519635483/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8715414979/10000000000) := sin_encl2 _ (2237/1024) (iadd (1519635483/2000000000) (8715414979/10000000000) (imul_nn (8138790471/10000000000) (8174801923/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-8447079/156250000) (8447079/156250000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-6526882547/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2483439899/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1519635483/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8715414979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1940454897/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1241719357/10000000000) := imul_px (-1940454897/10000000000) (-1241719357/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1899543447/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (647777463/2500000000) := imul_nn (1899543447/10000000000) (647777463/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2898791269/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (620738761/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-6355740889/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2158758109/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (7779486389397784889/320000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1766036221314914527/72000000000000000) := imul_nn (7779486389397784889/320000000000000000) (1766036221314914527/72000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (5726189/1048576) (5954579/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (11407/2048) (114195/1048576) (by norm_num) hx5
  have hc5r : (680417517/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1034289707/1250000000) := cos_encl2 _ (11407/2048) (isub (680417517/1000000000) (1034289707/1250000000) (imul_nn (751682557/1000000000) (945208407/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-890813/12500000) (890813/12500000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-7367292209/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1136296473/2000000000) := sin_encl2 _ (11407/2048) (iadd (-7367292209/10000000000) (-1136296473/2000000000) (imul_py (-6543790057/10000000000) (-6504984517/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-102937769/1250000000) (102937769/1250000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (680417517/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1034289707/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-7367292209/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1136296473/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1360834141/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1011821059/5000000000) := imul_nn (1360834141/10000000000) (1011821059/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-900905877/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1136295727/10000000000) := imul_px (-900905877/5000000000) (-1136295727/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (425962541/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3494776103/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-8157552643/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1090762389/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-436847013/5000000000) (0) hM hS5 (by norm_num)
  have e2 := imul_px (-124323368267/10000000000) (-2059524141/250000000) hT hI5 (by norm_num)
  have e3 := icmul (1360834141/2000000000) (1011821059/1000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (-29598222897/2500000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (-1445255101/200000000) := iadd (-29598222897/2500000000) (-1445255101/200000000) (iadd (-125197062293/10000000000) (-2059524141/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1608563231/250000000) (53261358581/5000000000) hT hS5 (by norm_num)
  have f2 := imul_nx (0) (1019694081/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (-900905877/1000000000) (-1136295727/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (34502156897/5000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (28882943983/2500000000) := isub (34502156897/5000000000) (28882943983/2500000000) (isub (63322835159/10000000000) (53261358581/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-50591053/2000000000) (0) hM hr5 (by norm_num)
  have u2 := imul_px (-5492022327/2000000000) (-4290995921/2500000000) hT hi5 (by norm_num)
  have hY := iadd (-277130669/100000000) (-4290995921/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (10277841603/5000000000) (15420434001/5000000000) hT hr5 (by norm_num)
  have v2 := imul_nx (0) (22522647/1000000000) hM hi5 (by norm_num)
  have hYI := isub (635326773/312500000) (15420434001/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2323910667439/10000000000) (-1140836593967/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (14501/1280) (76201388889/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-47027635051/1000000000) (-155248938637/5000000000) hw hr5 (by norm_num)
  have g2 := imul_px (-5492022327/2000000000) (-12872987763/10000000000) hwi hi5 (by norm_num)
  have hZ := iadd (-99547292429/2000000000) (-323370865037/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3083352481/2000000000) (15420434001/5000000000) hwi hr5 (by norm_num)
  have g4 := imul_nx (51853109877/2000000000) (6542577431/156250000) hw hi5 (by norm_num)
  have hZI := isub (-403308193179/10000000000) (-228424681383/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-118106507449/10000000000) ≤ PRe2 5 σ t ∧ PRe2 5 σ t ≤ (-63795736017/10000000000) := PRe2_encl 5 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (46862076573/10000000000) ≤ PIm2 5 σ t ∧ PIm2 5 σ t ≤ (101559469541/10000000000) := PIm2_encl 5 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (63795736017/10000000000)^2 ≤ PRe2 5 σ t ^ 2 := sq_lo_neg (d := (63795736017/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (46862076573/10000000000)^2 ≤ PIm2 5 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 5 σ t (7/8) (1) (10973/720) (1025797/4194304) (63795736017/10000000000) (46862076573/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (10973/720) ≤ t) (h4 : t ≤ (9797/640)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (10973/720) ≤ t ∧ t ≤ (9797/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2r : (422550222904114479/40000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3395381463977245349/320000000000000000) := imul_nn (422550222904114479/40000000000000000) (3395381463977245349/320000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2244251/524288) (2269029/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (8815/2048) (12389/524288) (by norm_num) hx2
  have hc2r : (-837274359/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1875744663/5000000000) := cos_encl2 _ (8815/2048) (isub (-837274359/2000000000) (-1875744663/5000000000) (imul_py (-793896937/2000000000) (-992094109/2500000000) pt12.1 hd2.1 (by norm_num)) (imul_nx (-21688711/1000000000) (21688711/1000000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1854441693/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9082046951/10000000000) := sin_encl2 _ (8815/2048) (iadd (-1854441693/2000000000) (-9082046951/10000000000) (imul_py (-9178408977/10000000000) (-9175846439/10000000000) pt12.2 hd2.1 (by norm_num)) (imul_nx (-1465617/156250000) (1465617/156250000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-837274359/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1875744663/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1854441693/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9082046951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2960212583/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2432539277/10000000000) := imul_px (-2960212583/10000000000) (-2432539277/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1639110757/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-294448871/500000000) := imul_px (-1639110757/2500000000) (-294448871/500000000) hp2 hs2 (by norm_num)
  have hS2 : (7039787417/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7567460723/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1639110757/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-294448871/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3r : (6027536321772472097/360000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (10763104592090183203/640000000000000000) := imul_nn (6027536321772472097/360000000000000000) (10763104592090183203/640000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (4379641/1048576) (4457479/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4315/1024) (38919/1048576) (by norm_num) hx3
  have hc3r : (-319204021/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2225998823/5000000000) := cos_encl2 _ (4315/1024) (isub (-319204021/625000000) (-2225998823/5000000000) (imul_py (-956255533/2000000000) (-4777984317/10000000000) pt15.1 hd3.1 (by norm_num)) (imul_nx (-325986671/10000000000) (325986671/10000000000) pt15.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2240091269/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2149847779/2500000000) := sin_encl2 _ (4315/1024) (iadd (-2240091269/2500000000) (-2149847779/2500000000) (imul_py (-8782902931/10000000000) (-8776853261/10000000000) pt15.2 hd3.1 (by norm_num)) (imul_nx (-35492429/2000000000) (35492429/2000000000) pt15.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-319204021/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2225998823/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2240091269/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2149847779/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-29486813/100000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2240546639/10000000000) := imul_px (-29486813/100000000) (-2240546639/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5173270699/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-865559167/2000000000) := imul_px (-5173270699/10000000000) (-865559167/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (4091106117/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1331728521/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-11729713727/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-2043354651/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4r : (2535301337426387689/120000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (679076292795014083/32000000000000000) := imul_nn (2535301337426387689/120000000000000000) (679076292795014083/32000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (2388479/1048576) (2486785/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (4761/2048) (49153/1048576) (by norm_num) hx4
  have hc4r : (-7186683543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6495695249/10000000000) := cos_encl2 _ (4761/2048) (isub (-7186683543/10000000000) (-6495695249/10000000000) (imul_py (-6844949593/10000000000) (-6837429199/10000000000) pt18.1 hd4.1 (by norm_num)) (imul_px (-6834679/200000000) (6834679/200000000) pt18.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3480651417/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (761103947/1000000000) := sin_encl2 _ (4761/2048) (iadd (3480651417/5000000000) (761103947/1000000000) (imul_nn (58257331/80000000) (7290175929/10000000000) pt18.2 hd4.1 (by norm_num)) (imul_nx (-320863541/10000000000) (320863541/10000000000) pt18.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-7186683543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6495695249/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3480651417/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (761103947/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-3593342629/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-85346953/312500000) := imul_px (-3593342629/10000000000) (-85346953/312500000) hp4 hc4 (by norm_num)
  have hi4 : (585373261/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3805520643/10000000000) := imul_nn (585373261/2000000000) (3805520643/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (15555109/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (648952897/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-4401423711/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1602813153/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp22 rp23 h1 h2
  have hx5r : (5886787404376380497/240000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1576766322812559703/64000000000000000) := imul_nn (5886787404376380497/240000000000000000) (1576766322812559703/64000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (744279/131072) (758569/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (11741/2048) (7145/131072) (by norm_num) hx5
  have hc5r : (8226086967/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8808861967/10000000000) := cos_encl2 _ (11741/2048) (isub (8226086967/10000000000) (8808861967/10000000000) (imul_nn (4255571107/5000000000) (1664806/1953125) pt21.1 hd5.1 (by norm_num)) (imul_nx (-285055247/10000000000) (285055247/10000000000) pt21.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5693867777/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2378399197/5000000000) := sin_encl2 _ (11741/2048) (iadd (-5693867777/10000000000) (-2378399197/5000000000) (imul_py (-5229217821/10000000000) (-104428967/200000000) pt21.2 hd5.1 (by norm_num)) (imul_px (-116162489/2500000000) (116162489/2500000000) pt21.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (8226086967/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (8808861967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5693867777/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2378399197/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (3008409009/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (3939444361/10000000000) := imul_nn (3008409009/10000000000) (3939444361/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2546376069/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1739635771/10000000000) := imul_px (-2546376069/10000000000) (-1739635771/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3506172497/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (6535255949/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-11349223491/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-8150888383/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp25 rp26 h1 h2
  have hx6r : (19660976655829198733/720000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (3510773504007194833/128000000000000000) := imul_nn (19660976655829198733/720000000000000000) (3510773504007194833/128000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (569945/262144) (601767/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (4577/2048) (15911/262144) (by norm_num) hx6
  have hc6r : (-6641219839/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-141848007/250000000) := cos_encl2 _ (4577/2048) (isub (-6641219839/10000000000) (-141848007/250000000) (imul_py (-6163246351/10000000000) (-768986721/1250000000) pt24.1 hd6.1 (by norm_num)) (imul_px (-29873343/625000000) (29873343/625000000) pt24.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (3743167089/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8249004101/10000000000) := sin_encl2 _ (4577/2048) (iadd (3743167089/5000000000) (8249004101/10000000000) (imul_nn (7860416411/10000000000) (1968730467/2500000000) pt24.2 hd6.1 (by norm_num)) (imul_nx (-374082233/10000000000) (374082233/10000000000) pt24.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-6641219839/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-141848007/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (3743167089/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8249004101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-2711267537/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1851562999/10000000000) := imul_px (-2711267537/10000000000) (-1851562999/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (2443005661/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3367642929/10000000000) := imul_nn (2443005661/10000000000) (3367642929/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1242039/15625000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (93673859/200000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-890621783/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2391622727/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp28 rp29 h1 h2
  have hx7r : (21352472065573700767/720000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (4766020432575907647/160000000000000000) := imul_nn (21352472065573700767/720000000000000000) (4766020432575907647/160000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (4743199/1048576) (4881377/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (9399/2048) (69089/1048576) (by norm_num) hx7
  have hc7r : (-1881136977/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-142666527/2500000000) := cos_encl2 _ (9399/2048) (isub (-1881136977/10000000000) (-142666527/2500000000) (imul_py (-245446697/2000000000) (-191339/1562500) pt27.1 hd7.1 (by norm_num)) (imul_nx (-163475873/2500000000) (163475873/2500000000) pt27.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-5002634829/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4911003207/5000000000) := sin_encl2 _ (9399/2048) (iadd (-5002634829/5000000000) (-4911003207/5000000000) (imul_py (-9924409201/10000000000) (-9902866871/10000000000) pt27.2 hd7.1 (by norm_num)) (imul_nx (-80860457/10000000000) (80860457/10000000000) pt27.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1881136977/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-142666527/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-5002634829/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4911003207/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-142200643/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-33824047/2000000000) := imul_px (-142200643/2000000000) (-33824047/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3781637903/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-727702249/2500000000) := imul_px (-3781637903/10000000000) (-727702249/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (16780349/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (902914543/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-12687855733/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-153881089/200000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp31 rp32 h1 h2
  have hx8r : (22817712036842580673/720000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (20372288783846082419/640000000000000000) := imul_nn (22817712036842580673/720000000000000000) (20372288783846082419/640000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 5 (288711/1048576) (436281/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (177/512) (73785/1048576) (by norm_num) hx8
  have hc8r : (228665939/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (964681819/1000000000) := cos_encl2 _ (177/512) (isub (228665939/250000000) (964681819/1000000000) (imul_nn (1877016299/2000000000) (1881674851/2000000000) pt30.1 hd8.1 (by norm_num)) (imul_px (-47688787/2000000000) (47688787/2000000000) pt30.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (2718155847/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2025310311/5000000000) := sin_encl2 _ (177/512) (iadd (2718155847/10000000000) (2025310311/5000000000) (imul_nn (845048399/2500000000) (3388582873/10000000000) pt30.2 hd8.1 (by norm_num)) (imul_px (-662037749/10000000000) (662037749/10000000000) pt30.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (228665939/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (964681819/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (2718155847/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2025310311/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2493618141/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (3410666659/10000000000) := imul_nn (2493618141/10000000000) (3410666659/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (148208403/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (716055617/5000000000) := imul_nn (148208403/2000000000) (716055617/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1288759943/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3962619687/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-5973406859/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-391371451/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp34 rp35 h1 h2
  have hx9r : (6027536321775017833/180000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (21526209184171676467/640000000000000000) := imul_nn (6027536321775017833/180000000000000000) (21526209184171676467/640000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (1085423/524288) (1163281/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (549/256) (38929/524288) (by norm_num) hx9
  have hc9r : (-302567381/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1197286117/2500000000) := cos_encl2 _ (549/256) (isub (-302567381/500000000) (-1197286117/2500000000) (imul_py (-5427727131/10000000000) (-5412764957/10000000000) pt33.1 hd9.1 (by norm_num)) (imul_px (-623620489/10000000000) (623620489/10000000000) pt33.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (199315721/250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1100226419/1250000000) := sin_encl2 _ (549/256) (iadd (199315721/250000000) (1100226419/1250000000) (imul_nn (8375643957/10000000000) (1679759247/2000000000) pt33.2 hd9.1 (by norm_num)) (imul_nx (-403015117/10000000000) (403015117/10000000000) pt33.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-302567381/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1197286117/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (199315721/250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1100226419/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-504279209/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-303246753/2500000000) := imul_px (-504279209/2500000000) (-303246753/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (2019294949/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2933938517/10000000000) := imul_nn (2019294949/10000000000) (2933938517/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (11208061/200000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3356126181/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-9927518769/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3328004699/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp37 rp38 h1 h2
  have hx10r : (2526626622541339603/72000000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (11279213078035703793/320000000000000000) := imul_nn (2526626622541339603/72000000000000000) (11279213078035703793/320000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (963669/262144) (1004459/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (961/256) (20395/262144) (by norm_num) hx10
  have hc10r : (-8630373767/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3855634383/5000000000) := cos_encl2 _ (961/256) (isub (-8630373767/10000000000) (-3855634383/5000000000) (imul_py (-8183204413/10000000000) (-203960953/250000000) pt36.1 hd10.1 (by norm_num)) (imul_nx (-223584677/5000000000) (223584677/5000000000) pt36.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-6384282047/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-159174003/312500000) := sin_encl2 _ (961/256) (iadd (-6384282047/10000000000) (-159174003/312500000) (imul_py (-28738113/50000000) (-5730227543/10000000000) pt36.2 hd10.1 (by norm_num)) (imul_nx (-636659447/10000000000) (636659447/10000000000) pt36.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (-8630373767/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3855634383/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-6384282047/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-159174003/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (-682291271/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1828628671/10000000000) := imul_px (-682291271/2500000000) (-1828628671/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-504722047/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-301968617/2500000000) := imul_px (-504722047/2500000000) (-301968617/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (-1084381017/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4883623691/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-11946406957/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-4535879167/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_nx (-1220905923/5000000000) (1084381017/10000000000) hM hS10 (by norm_num)
  have e2 := imul_px (-182873357747/10000000000) (-69128058471/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (-682291271/250000000) (-1828628671/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (-212606820433/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (-21582491041/2500000000) := iadd (-212606820433/10000000000) (-21582491041/2500000000) (iadd (-185315169593/10000000000) (-34021838727/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-16599501287/5000000000) (74757595783/10000000000) hT hS10 (by norm_num)
  have f2 := imul_nx (1700954687/10000000000) (5973203479/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (-504722047/250000000) (-301968617/250000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (-27093461373/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (2913922593/312500000) := isub (-27093461373/10000000000) (2913922593/312500000) (isub (-39172206053/10000000000) (9132080137/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (685735751/10000000000) (682291271/5000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-30904761841/10000000000) (-18408342413/10000000000) hT hi10 (by norm_num)
  have hY := iadd (-3021902609/1000000000) (-17043759871/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10444386847/2500000000) (-13934404449/5000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (18118117/400000000) (504722047/5000000000) hM hi10 (by norm_num)
  have hYI := isub (-21393495741/5000000000) (-28321761823/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-293302029419/1250000000) (-1162267833719/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (9797/2560) hT h2s (by norm_num)
  have g1 := imul_nx (425071256823/10000000000) (320187863103/5000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-7726190461/10000000000) (0) hwi hi10 (by norm_num)
  have hZ := iadd (208672533181/5000000000) (320187863103/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-10444386847/10000000000) (0) hwi hr10 (by norm_num)
  have g4 := imul_nx (56154945653/2000000000) (473715202169/10000000000) hw hi10 (by norm_num)
  have hZI := isub (-60519948627/1250000000) (-56154945653/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-40121412989/2000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (-65883986733/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-2120905463/1250000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (22459845863/2000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (65883986733/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_neg (d := (65883986733/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 10 σ t (1/2) (5/8) (9797/640) (331589/1048576) (65883986733/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (9797/640) ≤ t) (h4 : t ≤ (44281/2880)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9797/640) ≤ t ∧ t ≤ (44281/2880) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2r : (3395381463968330079/320000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (15346625151207145177/1440000000000000000) := imul_nn (3395381463968330079/320000000000000000) (15346625151207145177/1440000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1134291/262144) (1146669/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (4455/1024) (6189/262144) (by norm_num) hx2
  have hc2r : (-752083659/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-663563533/2000000000) := cos_encl2 _ (4455/1024) (isub (-752083659/2000000000) (-663563533/2000000000) (imul_py (-3539611219/10000000000) (-3538624741/10000000000) pt39.1 hd2.1 (by norm_num)) (imul_nx (-55201769/2500000000) (55201769/2500000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-75489349/80000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9266427583/10000000000) := sin_encl2 _ (4455/1024) (iadd (-75489349/80000000) (-9266427583/10000000000) (imul_py (-2338150343/2500000000) (-2337498709/2500000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-83567253/10000000000) (83567253/10000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-752083659/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-663563533/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-75489349/80000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9266427583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-166188619/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-134458629/625000000) := imul_px (-166188619/625000000) (-134458629/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-6672380397/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-6008533439/10000000000) := imul_px (-6672380397/10000000000) (-6008533439/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (458811381/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (490541371/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-6672380397/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-6008533439/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3r : (5381552296036171433/320000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (48647650754551944719/2880000000000000000) := imul_nn (5381552296036171433/320000000000000000) (48647650754551944719/2880000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2228737/524288) (2267647/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4391/1024) (19455/524288) (by norm_num) hx3
  have hc3r : (-178201089/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3775852927/10000000000) := cos_encl2 _ (4391/1024) (isub (-178201089/400000000) (-3775852927/10000000000) (imul_py (-1029214317/2500000000) (-1028505721/2500000000) pt40.1 hd3.1 (by norm_num)) (imul_nx (-338169957/10000000000) (338169957/10000000000) pt40.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2316506241/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8954218351/10000000000) := sin_encl2 _ (4391/1024) (iadd (-2316506241/2500000000) (-8954218351/10000000000) (imul_py (-142394669/156250000) (-9106984499/10000000000) pt40.2 hd3.1 (by norm_num)) (imul_nx (-38191537/2500000000) (38191537/2500000000) pt40.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-178201089/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3775852927/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2316506241/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8954218351/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2572111919/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-950132419/5000000000) := imul_px (-2572111919/10000000000) (-950132419/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5349743569/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4506368923/10000000000) := imul_px (-5349743569/10000000000) (-4506368923/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4768870177/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2974198549/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-6011061983/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-5257451181/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4r : (6790762927941215763/320000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3069325030239462959/144000000000000000) := imul_nn (6790762927941215763/320000000000000000) (3069325030239462959/144000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (2486777/1048576) (2585095/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (4953/2048) (49159/1048576) (by norm_num) hx4
  have hc4r : (-3903789397/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1435774227/2000000000) := cos_encl2 _ (4953/2048) (isub (-3903789397/5000000000) (-1435774227/2000000000) (imul_py (-7497344553/10000000000) (-234034543/312500000) pt41.1 hd4.1 (by norm_num)) (imul_px (-310234241/10000000000) (310234241/10000000000) pt41.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (250345113/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6968876131/10000000000) := sin_encl2 _ (4953/2048) (iadd (250345113/400000000) (6968876131/10000000000) (imul_nn (3305057951/5000000000) (3308694027/5000000000) pt41.2 hd4.1 (by norm_num)) (imul_nx (-351488077/10000000000) (351488077/10000000000) pt41.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-3903789397/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1435774227/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (250345113/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (6968876131/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-487973791/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-754585619/2500000000) := imul_px (-487973791/1250000000) (-754585619/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2631427957/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3484438897/10000000000) := imul_nn (2631427957/10000000000) (3484438897/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (865079849/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1465027311/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-9390696009/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1406092693/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp22 rp23 h1 h2
  have hx5r : (15767663228107737099/640000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (7126752020053379219/288000000000000000) := imul_nn (15767663228107737099/640000000000000000) (7126752020053379219/288000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (6068545/1048576) (6182591/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2991/512) (57023/1048576) (by norm_num) hx5
  have hc5r : (87959099/100000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (463695433/500000000) := cos_encl2 _ (2991/512) (isub (87959099/100000000) (463695433/500000000) (imul_nn (9028224527/10000000000) (9041594033/10000000000) pt42.1 hd5.1 (by norm_num)) (imul_nx (-232314627/10000000000) (232314627/10000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4763646681/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1886970667/5000000000) := sin_encl2 _ (2991/512) (iadd (-4763646681/10000000000) (-1886970667/5000000000) (imul_py (-854390481/2000000000) (-426563561/1000000000) pt42.2 hd5.1 (by norm_num)) (imul_px (-122923569/2500000000) (122923569/2500000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (87959099/100000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (463695433/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4763646681/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1886970667/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (201050137/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (829483929/2000000000) := imul_nn (201050137/625000000) (829483929/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2130368387/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-138018953/1000000000) := imul_px (-2130368387/10000000000) (-138018953/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (4081882041/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7077474267/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-2880266099/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1682130599/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp25 rp26 h1 h2
  have hx6r : (17553867520018104437/640000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (15868180211385382709/576000000000000000) := imul_nn (17553867520018104437/640000000000000000) (15868180211385382709/576000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (2406219/1048576) (2533557/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (603/256) (63669/1048576) (by norm_num) hx6
  have hc6r : (-749559731/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1655811383/2500000000) := cos_encl2 _ (603/256) (isub (-749559731/1000000000) (-1655811383/2500000000) (imul_py (-7065934193/10000000000) (-7052908649/10000000000) pt43.1 hd6.1 (by norm_num)) (imul_px (-429663117/10000000000) (429663117/10000000000) pt43.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (6634113323/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7505237629/10000000000) := sin_encl2 _ (603/256) (iadd (6634113323/10000000000) (7505237629/10000000000) (imul_nn (1765788311/2500000000) (1769049427/2500000000) pt43.2 hd6.1 (by norm_num)) (imul_nx (-429039921/10000000000) (429039921/10000000000) pt43.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-749559731/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1655811383/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (6634113323/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (7505237629/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3060065793/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2161355069/10000000000) := imul_px (-3060065793/10000000000) (-2161355069/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (2164901541/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1532000719/5000000000) := imul_nn (2164901541/10000000000) (1532000719/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (127727031/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2458059599/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1871232571/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-5346651557/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp28 rp29 h1 h2
  have hx7r : (19064081730285751063/640000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (7180570609196480777/240000000000000000) := imul_nn (19064081730285751063/640000000000000000) (7180570609196480777/240000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (4880999/1048576) (5019033/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2417/512) (69017/1048576) (by norm_num) hx7
  have hc7r : (-28760713/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (92664393/1250000000) := cos_encl2 _ (2417/512) (isub (-28760713/500000000) (92664393/1250000000) (imul_nn (16592079/2000000000) (83140489/10000000000) pt44.1 hd7.1 (by norm_num)) (imul_nx (-131634931/2000000000) (131634931/2000000000) pt44.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-10005126663/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9972521647/10000000000) := sin_encl2 _ (2417/512) (iadd (-10005126663/10000000000) (-9972521647/10000000000) (imul_py (-9999654377/10000000000) (-9977993933/10000000000) pt44.2 hd7.1 (by norm_num)) (imul_px (-2736143/5000000000) (2736143/5000000000) pt44.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-28760713/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (92664393/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-10005126663/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9972521647/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-217410637/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (140095447/5000000000) := imul_px (-217410637/10000000000) (140095447/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-236348991/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-369426883/1250000000) := imul_px (-236348991/625000000) (-369426883/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (804405611/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1299077523/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-13137746711/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-8302066621/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp31 rp32 h1 h2
  have hx8r : (20372288783828193097/640000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (92079750907164272287/2880000000000000000) := imul_nn (20372288783828193097/640000000000000000) (92079750907164272287/2880000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 5 (435645/1048576) (583235/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (995/2048) (73795/1048576) (by norm_num) hx8
  have hc8r : (4246154491/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4585727183/5000000000) := cos_encl2 _ (995/2048) (isub (4246154491/5000000000) (4585727183/5000000000) (imul_nn (4410466199/5000000000) (176856619/200000000) pt45.1 hd8.1 (by norm_num)) (imul_px (-41077927/1250000000) (41077927/1250000000) pt45.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (807124319/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1322959603/2500000000) := sin_encl2 _ (995/2048) (iadd (807124319/2000000000) (1322959603/2500000000) (imul_nn (465794817/1000000000) (4669511837/10000000000) pt45.2 hd8.1 (by norm_num)) (imul_px (-24893063/400000000) (24893063/400000000) pt45.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (4246154491/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (4585727183/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (807124319/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1322959603/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1157615331/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (3242600099/10000000000) := imul_nn (1157615331/5000000000) (3242600099/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (110021843/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (187094817/1000000000) := imul_nn (110021843/1000000000) (187094817/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (3119636273/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8438910191/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-12037528281/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-6431118451/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp34 rp35 h1 h2
  have hx9r : (5381552296038444337/160000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (97295301509064612191/2880000000000000000) := imul_nn (5381552296038444337/160000000000000000) (97295301509064612191/2880000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (2326545/1048576) (2482159/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (587/256) (77807/1048576) (by norm_num) hx9
  have hc9r : (-44793489/62500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6035171023/10000000000) := cos_encl2 _ (587/256) (isub (-44793489/62500000) (-6035171023/10000000000) (imul_py (-132203271/200000000) (-6591965713/10000000000) pt46.1 hd9.1 (by norm_num)) (imul_px (-55679469/1000000000) (55679469/1000000000) pt46.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (6992566237/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3997102923/5000000000) := sin_encl2 _ (587/256) (iadd (6992566237/10000000000) (3997102923/5000000000) (imul_nn (3741528573/5000000000) (7503714937/10000000000) pt46.2 hd9.1 (by norm_num)) (imul_nx (-490490909/10000000000) (490490909/10000000000) pt46.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-44793489/62500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6035171023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (6992566237/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3997102923/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-119449361/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1528578667/10000000000) := imul_px (-119449361/500000000) (-1528578667/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (442766557/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2664736553/10000000000) := imul_nn (442766557/2500000000) (2664736553/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (730649053/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1727582881/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-10266462053/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1883190949/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-1727582881/5000000000) (-136996697/5000000000) hM hS9 (by norm_num)
  have e2 := imul_px (-157850418809/10000000000) (-57655067897/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-1075044249/500000000) (-13757208003/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-182806469551/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (-35843134647/5000000000) := iadd (-182806469551/10000000000) (-35843134647/5000000000) (iadd (-161305584571/10000000000) (-57929061291/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5592319353/5000000000) (106248746603/10000000000) hT hS9 (by norm_num)
  have f2 := imul_nx (1412393211/10000000000) (5133231027/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (3984899013/2500000000) (23982628977/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (-8965610649/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (4444837867/500000000) := isub (-8965610649/5000000000) (4444837867/500000000) (isub (6051407679/10000000000) (6552272087/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (573217/10000000) (119449361/1000000000) hM hr9 (by norm_num)
  have u2 := imul_nn (27111149743/10000000000) (40971249759/10000000000) hT hi9 (by norm_num)
  have hY := iadd (27684366743/10000000000) (42165743369/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-36731508017/10000000000) (-37438713/16000000) hT hr9 (by norm_num)
  have v2 := imul_py (-1332368277/10000000000) (-132829967/2000000000) hM hi9 (by norm_num)
  have hYI := isub (-18033679091/5000000000) (-5516706837/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2367138022039/10000000000) (-2345166235351/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (4804796007/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (22404819237/625000000) (565506248263/10000000000) hw hr9 (by norm_num)
  have g2 := imul_nn (0) (256070311/250000000) hwi hi9 (by norm_num)
  have hZ := iadd (22404819237/625000000) (575749060703/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1836575401/2000000000) (0) hwi hr9 (by norm_num)
  have g4 := imul_py (-630779921333/10000000000) (-415344471847/10000000000) hw hi9 (by norm_num)
  have hZI := isub (203080797421/5000000000) (630779921333/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-200570108757/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (-80197442843/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-3137052117/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (112770991259/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (80197442843/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_neg (d := (80197442843/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 9 σ t (1/2) (5/8) (44281/2880) (699051/2097152) (80197442843/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (10973/720) ≤ t) (h4 : t ≤ (44281/2880)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (10973/720) ≤ t ∧ t ≤ (44281/2880) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2r : (422550222904114479/40000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (15346625151207145177/1440000000000000000) := imul_nn (422550222904114479/40000000000000000) (15346625151207145177/1440000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1122003/262144) (1146669/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (4431/1024) (12333/262144) (by norm_num) hx2
  have hc2r : (-2096902907/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-20735479/62500000) := cos_encl2 _ (4431/1024) (isub (-2096902907/5000000000) (-20735479/62500000) (imul_py (-3757820607/10000000000) (-3753661847/10000000000) pt47.1 hd2.1 (by norm_num)) (imul_nx (-435985207/10000000000) (435985207/10000000000) pt47.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1180484199/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4540015969/5000000000) := sin_encl2 _ (4431/1024) (iadd (-1180484199/1250000000) (-4540015969/5000000000) (imul_py (-4633540339/5000000000) (-2314206213/2500000000) pt47.2 hd2.1 (by norm_num)) (imul_nx (-88396457/5000000000) (88396457/5000000000) pt47.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2096902907/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-20735479/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1180484199/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4540015969/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2719347217/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-986350937/5000000000) := imul_px (-2719347217/10000000000) (-986350937/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-382724733/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-5399018037/10000000000) := imul_px (-382724733/625000000) (-5399018037/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7280652783/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4013649063/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-382724733/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-5399018037/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp51 rp52 h1 h2
  have hx3r : (6027536321772472097/360000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (48647650754551944719/2880000000000000000) := imul_nn (6027536321772472097/360000000000000000) (48647650754551944719/2880000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2189833/524288) (2267639/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4353/1024) (38903/524288) (by norm_num) hx3
  have hc3r : (-1279137963/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3775456989/10000000000) := cos_encl2 _ (4353/1024) (isub (-1279137963/2500000000) (-3775456989/10000000000) (imul_py (-4452132643/10000000000) (-2219938099/5000000000) pt50.1 hd3.1 (by norm_num)) (imul_nx (-664419209/10000000000) (664419209/10000000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2321150233/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1074904983/1250000000) := sin_encl2 _ (4353/1024) (iadd (-2321150233/2500000000) (-1074904983/1250000000) (imul_py (-4477122819/5000000000) (-4464797579/5000000000) pt50.2 hd3.1 (by norm_num)) (imul_nx (-165177647/5000000000) (165177647/5000000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1279137963/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3775456989/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2321150233/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1074904983/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-643749209/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-207032469/1250000000) := imul_px (-643749209/2500000000) (-207032469/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (-186905703/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-943102711/2500000000) := imul_px (-186905703/400000000) (-943102711/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (4705655947/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3185519187/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-10796238303/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-9171428881/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp54 rp55 h1 h2
  have hx4r : (2535301337426387689/120000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3069325030239462959/144000000000000000) := imul_nn (2535301337426387689/120000000000000000) (3069325030239462959/144000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1194303/524288) (1292481/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (4857/2048) (49089/524288) (by norm_num) hx4
  have hc4r : (-391541509/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6495767657/10000000000) := cos_encl2 _ (4857/2048) (isub (-391541509/500000000) (-6495767657/10000000000) (imul_py (-28716131/40000000) (-7147565087/10000000000) pt53.1 hd4.1 (by norm_num)) (imul_px (-65179743/1000000000) (65179743/1000000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (6258743133/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (954200039/1250000000) := sin_encl2 _ (4857/2048) (iadd (6258743133/10000000000) (954200039/1250000000) (imul_nn (17327287/25000000) (1392285729/2000000000) pt53.2 hd4.1 (by norm_num)) (imul_nx (-672171667/10000000000) (672171667/10000000000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-391541509/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6495767657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (6258743133/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (954200039/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-3292459729/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-287074959/1250000000) := imul_px (-3292459729/10000000000) (-287074959/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (442559777/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1604767377/5000000000) := imul_nn (442559777/2000000000) (1604767377/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (706598109/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2037219351/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-4291719709/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5961894127/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5r : (5886787404376380497/240000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (7126752020053379219/288000000000000000) := imul_nn (5886787404376380497/240000000000000000) (7126752020053379219/288000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1488643/262144) (1545725/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (11853/2048) (28541/262144) (by norm_num) hx5
  have hc5r : (8227000691/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2328662247/2500000000) := cos_encl2 _ (11853/2048) (isub (8227000691/10000000000) (2328662247/2500000000) (imul_nn (8744755627/10000000000) (2199223513/2500000000) pt56.1 hd5.1 (by norm_num)) (imul_nx (-64719367/1250000000) (64719367/1250000000) pt56.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2856625547/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3769537223/10000000000) := sin_encl2 _ (11853/2048) (iadd (-2856625547/5000000000) (-3769537223/10000000000) (imul_py (-4755486837/10000000000) (-118182537/250000000) pt56.2 hd5.1 (by norm_num)) (imul_px (-957764257/10000000000) (957764257/10000000000) pt56.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (8227000691/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2328662247/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2856625547/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3769537223/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (2460445669/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (851628997/2500000000) := imul_nn (2460445669/10000000000) (851628997/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1044713613/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-563676963/5000000000) := imul_px (-1044713613/5000000000) (-563676963/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (3873641887/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (748095469/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-2668216661/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-7089248053/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp60 rp61 h1 h2
  have hx6r : (19660976655829198733/720000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (15868180211385382709/576000000000000000) := imul_nn (19660976655829198733/720000000000000000) (15868180211385382709/576000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (569945/262144) (633511/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (4701/2048) (31783/262144) (by norm_num) hx6
  have hc6r : (-942034181/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5671935071/10000000000) := cos_encl2 _ (4701/2048) (isub (-942034181/1250000000) (-5671935071/10000000000) (imul_py (-828557931/1250000000) (-6579745071/10000000000) pt59.1 hd6.1 (by norm_num)) (imul_px (-90781/1000000) (90781/1000000) pt59.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (6628870273/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (829120613/1000000000) := sin_encl2 _ (4701/2048) (iadd (6628870273/10000000000) (829120613/1000000000) (imul_nn (7432521907/10000000000) (116993039/156250000) pt59.2 hd6.1 (by norm_num)) (imul_nx (-401825817/5000000000) (401825817/5000000000) pt59.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-942034181/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5671935071/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (6628870273/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (829120613/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-98372181/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1479508781/10000000000) := imul_px (-98372181/400000000) (-1479508781/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1729122717/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1352830473/5000000000) := imul_nn (1729122717/10000000000) (1352830473/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (707168681/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6001445909/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-8943743927/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-4383587107/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp63 rp64 h1 h2
  have hx7r : (21352472065573700767/720000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (7180570609196480777/240000000000000000) := imul_nn (21352472065573700767/720000000000000000) (7180570609196480777/240000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (592873/131072) (627351/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (9533/2048) (17239/131072) (by norm_num) hx7
  have hc7r : (-118048097/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (371154799/5000000000) := cos_encl2 _ (9533/2048) (isub (-118048097/625000000) (371154799/5000000000) (imul_py (-287859863/5000000000) (-142685057/2500000000) pt62.1 hd7.1 (by norm_num)) (imul_nx (-656524913/5000000000) (656524913/5000000000) pt62.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-10059134047/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9821344909/10000000000) := sin_encl2 _ (9533/2048) (iadd (-10059134047/10000000000) (-9821344909/10000000000) (imul_py (-1996682717/2000000000) (-9897065371/10000000000) pt62.2 hd7.1 (by norm_num)) (imul_nx (-37860231/5000000000) (37860231/5000000000) pt62.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-118048097/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (371154799/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-10059134047/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9821344909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-559748457/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (219988009/10000000000) := imul_px (-559748457/10000000000) (219988009/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1490543077/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2282165613/10000000000) := imul_px (-1490543077/5000000000) (-2282165613/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (170917781/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3110716959/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-11924830081/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-83321909/125000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp66 rp67 h1 h2
  have hx8r : (22817712036842580673/720000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (92079750907164272287/2880000000000000000) := imul_nn (22817712036842580673/720000000000000000) (92079750907164272287/2880000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 5 (288711/1048576) (583737/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (213/512) (147513/1048576) (by norm_num) hx8
  have hc8r : (8488038059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9715575803/10000000000) := cos_encl2 _ (213/512) (isub (8488038059/10000000000) (9715575803/10000000000) (imul_nn (9056550273/10000000000) (9147063589/10000000000) pt65.1 hd8.1 (by norm_num)) (imul_px (-284256107/5000000000) (284256107/5000000000) pt65.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (2714399357/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (266399721/500000000) := sin_encl2 _ (213/512) (iadd (2714399357/10000000000) (266399721/500000000) (imul_nn (1000300601/2500000000) (4041191373/10000000000) pt65.2 hd8.1 (by norm_num)) (imul_px (-1286803047/10000000000) (1286803047/10000000000) pt65.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (8488038059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (9715575803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (2714399357/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (266399721/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (892194541/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1324364413/5000000000) := imul_nn (892194541/5000000000) (1324364413/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (71328977/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (181569429/1250000000) := imul_nn (71328977/1250000000) (181569429/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (2638977987/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1108770343/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2270839653/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-651649661/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-3326311029/10000000000) (-41234031/625000000) hM hS8 (by norm_num)
  have e2 := imul_px (-34914948151/2000000000) (-79450574779/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (892194541/625000000) (1324364413/625000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (-20453242391/1250000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (-58920488667/10000000000) := iadd (-20453242391/1250000000) (-58920488667/10000000000) (iadd (-22237631473/1250000000) (-3204412771/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (40218757571/10000000000) (136381832107/10000000000) hT hS8 (by norm_num)
  have f2 := imul_nx (651649661/5000000000) (85156487/200000000) hM hI8 (by norm_num)
  have f3 := icmul (71328977/156250000) (181569429/156250000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (4868097953/2000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (130513478257/10000000000) := isub (4868097953/2000000000) (130513478257/10000000000) (isub (35960933221/10000000000) (27015706557/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-99327331/1000000000) (-44609727/1000000000) hM hr8 (by norm_num)
  have u2 := imul_nn (1087073423/1250000000) (22333544127/10000000000) hT hi8 (by norm_num)
  have hY := iadd (3851657037/5000000000) (21887446857/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (27194585273/10000000000) (20362562699/5000000000) hT hr8 (by norm_num)
  have v2 := imul_py (-544708287/10000000000) (-71328977/5000000000) hM hi8 (by norm_num)
  have hYI := isub (27337243227/10000000000) (8253966737/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2366825522039/10000000000) (-1162111583719/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (9525173611/2500000000) (4804796007/625000000) hT h2s (by norm_num)
  have g1 := imul_py (-313453949317/5000000000) (-41473184441/1000000000) hw hr8 (by norm_num)
  have g2 := imul_nn (1087073423/5000000000) (348961627/312500000) hwi hi8 (by norm_num)
  have hZ := iadd (-156183437947/2500000000) (-201782536173/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3399323159/5000000000) (20362562699/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-21487157929/625000000) (-66313784341/5000000000) hw hi8 (by norm_num)
  have hZI := isub (27885243/2000000) (364157089563/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-36215461161/2000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (-3348797427/500000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (322370583/625000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (120638159661/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3348797427/500000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_neg (d := (3348797427/500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (322370583/625000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (5/8) (3/4) (44281/2880) (4573923/16777216) (3348797427/500000000) (322370583/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (44281/2880) ≤ t) (h4 : t ≤ (88951/5760)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (44281/2880) ≤ t ∧ t ≤ (88951/5760) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2r : (1705180572351872163/160000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (30828067429033372567/2880000000000000000) := imul_nn (1705180572351872163/160000000000000000) (30828067429033372567/2880000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4586383/1048576) (4635761/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4503/1024) (24689/1048576) (by norm_num) hx2
  have hc2r : (-3321353317/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-287274917/1000000000) := cos_encl2 _ (4503/1024) (isub (-3321353317/10000000000) (-287274917/1000000000) (imul_py (-3097480539/10000000000) (-774155487/2500000000) pt68.1 hd2.1 (by norm_num)) (imul_nx (-111936389/5000000000) (111936389/5000000000) pt68.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-9581117701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4716310063/5000000000) := sin_encl2 _ (4503/1024) (iadd (-9581117701/10000000000) (-4716310063/5000000000) (imul_py (-95081867/100000000) (-9505551127/10000000000) pt68.2 hd2.1 (by norm_num)) (imul_nx (-72931001/10000000000) (72931001/10000000000) pt68.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3321353317/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-287274917/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-9581117701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4716310063/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2348552007/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1862746921/10000000000) := imul_px (-2348552007/10000000000) (-1862746921/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-423429681/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-764536993/1250000000) := imul_px (-423429681/625000000) (-764536993/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (7651447993/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8137253079/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-423429681/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-764536993/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3r : (24323825377235654509/1440000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (97722661689396130049/5760000000000000000) := imul_nn (24323825377235654509/1440000000000000000) (97722661689396130049/5760000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (4535273/1048576) (4613143/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4467/1024) (38935/1048576) (by norm_num) hx3
  have hc3r : (-3778560543/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3078614859/10000000000) := cos_encl2 _ (4467/1024) (isub (-3778560543/10000000000) (-3078614859/10000000000) (imul_py (-3429769887/10000000000) (-685481103/2000000000) pt69.1 hd3.1 (by norm_num)) (imul_nx (-2724927/78125000) (2724927/78125000) pt69.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1904157981/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9259610681/10000000000) := sin_encl2 _ (4467/1024) (iadd (-1904157981/2000000000) (-9259610681/10000000000) (imul_py (-9393438057/10000000000) (-9386962529/10000000000) pt69.2 hd3.1 (by norm_num)) (imul_nx (-15918981/1250000000) (15918981/1250000000) pt69.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-3778560543/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3078614859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1904157981/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9259610681/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-136347099/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-387341859/2500000000) := imul_px (-136347099/625000000) (-387341859/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-5496832219/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-233003151/500000000) := imul_px (-5496832219/10000000000) (-233003151/500000000) hp3 hs3 (by norm_num)
  have hS3 : (5469894409/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6587885643/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-2454341423/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-2694089741/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4r : (10231083434118096533/480000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (6165613485802725089/288000000000000000) := imul_nn (10231083434118096533/480000000000000000) (6165613485802725089/288000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (646237/262144) (670883/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (5145/2048) (12323/262144) (by norm_num) hx4
  have hc4r : (-1045075989/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1559649291/2000000000) := cos_encl2 _ (5145/2048) (isub (-1045075989/1250000000) (-1559649291/2000000000) (imul_py (-2020973283/2500000000) (-1614992247/2000000000) pt70.1 hd4.1 (by norm_num)) (imul_px (-13835739/500000000) (13835739/500000000) pt70.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (687495793/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1253298787/2000000000) := sin_encl2 _ (5145/2048) (iadd (687495793/1250000000) (1253298787/2000000000) (imul_nn (5879978151/10000000000) (367905133/625000000) pt70.2 hd4.1 (by norm_num)) (imul_nx (-380011807/10000000000) (380011807/10000000000) pt70.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-1045075989/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1559649291/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (687495793/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1253298787/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-4180304953/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-327875763/1000000000) := imul_px (-4180304953/10000000000) (-327875763/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (462490041/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (626649543/2000000000) := imul_nn (462490041/2000000000) (626649543/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (80599341/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3309128013/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-995925691/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-7643111249/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp22 rp23 h1 h2
  have hx5r : (23755840066817689309/960000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (14316111174900479549/576000000000000000) := imul_nn (23755840066817689309/960000000000000000) (14316111174900479549/576000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3091259/524288) (3148485/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (12187/2048) (28613/524288) (by norm_num) hx5
  have hc5r : (9260073277/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (300950771/312500000) := cos_encl2 _ (12187/2048) (isub (9260073277/10000000000) (300950771/312500000) (imul_nn (9438210737/10000000000) (2363071803/2500000000) pt71.1 hd5.1 (by norm_num)) (imul_nx (-8906873/500000000) (8906873/500000000) pt71.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1889972823/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1371684103/5000000000) := sin_encl2 _ (12187/2048) (iadd (-1889972823/5000000000) (-1371684103/5000000000) (imul_py (-816021847/2500000000) (-101850827/312500000) pt71.2 hd5.1 (by norm_num)) (imul_px (-257929129/5000000000) (257929129/5000000000) pt71.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (9260073277/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (300950771/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1889972823/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1371684103/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1693277009/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (861371703/2000000000) := imul_nn (1693277009/5000000000) (861371703/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1690443739/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-40131711/400000000) := imul_px (-1690443739/10000000000) (-40131711/400000000) hp5 hs5 (by norm_num)
  have hS5 : (2338071737/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (237999579/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-11649700649/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1080800503/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp25 rp26 h1 h2
  have hx6r : (79340901056846145001/2880000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (31875759309476777339/1152000000000000000) := imul_nn (79340901056846145001/2880000000000000000) (31875759309476777339/1152000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (2533287/1048576) (2660441/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (317/128) (63577/1048576) (by norm_num) hx6
  have hc6r : (-8243129933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7480369619/10000000000) := cos_encl2 _ (317/128) (isub (-8243129933/10000000000) (-7480369619/10000000000) (imul_py (-7868981783/10000000000) (-7854517769/10000000000) pt72.1 hd6.1 (by norm_num)) (imul_px (-7482963/200000000) (7482963/200000000) pt72.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (2841187913/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3323969381/5000000000) := sin_encl2 _ (317/128) (iadd (2841187913/5000000000) (3323969381/5000000000) (imul_nn (6159485979/10000000000) (6170828609/10000000000) pt72.2 hd6.1 (by norm_num)) (imul_nx (-477110153/10000000000) (477110153/10000000000) pt72.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-8243129933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7480369619/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (2841187913/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (3323969381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3365244809/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1220529627/5000000000) := imul_px (-3365244809/10000000000) (-1220529627/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (927161143/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1357005263/5000000000) := imul_nn (927161143/5000000000) (1357005263/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (262179733/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2587463637/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-9795378363/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2966196749/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp28 rp29 h1 h2
  have hx7r : (86166847310276956499/2880000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (14424221139058200167/480000000000000000) := imul_nn (86166847310276956499/2880000000000000000) (14424221139058200167/480000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (5018799/1048576) (5156689/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (9937/2048) (68945/1048576) (by norm_num) hx7
  have hc7r : (737964373/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (510797707/2500000000) := cos_encl2 _ (9937/2048) (isub (737964373/10000000000) (510797707/2500000000) (imul_nn (347268259/2500000000) (278416433/2000000000) pt73.1 hd7.1 (by norm_num)) (imul_nx (-651108663/10000000000) (651108663/10000000000) pt73.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-999416223/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9789694881/10000000000) := sin_encl2 _ (9937/2048) (iadd (-999416223/1000000000) (-9789694881/10000000000) (imul_py (-990263133/1000000000) (-9881225781/10000000000) pt73.2 hd7.1 (by norm_num)) (imul_px (-915309/100000000) (915309/100000000) pt73.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (737964373/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (510797707/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-999416223/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9789694881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (109350027/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (772253837/10000000000) := imul_nn (109350027/5000000000) (772253837/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-472179961/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-725308321/2500000000) := imul_px (-472179961/1250000000) (-725308321/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1529598719/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5947181111/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-13572818051/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-4416813391/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp31 rp32 h1 h2
  have hx8r : (92079750907083415181/2880000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (184968404574042347377/5760000000000000000) := imul_nn (92079750907083415181/2880000000000000000) (184968404574042347377/5760000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 5 (583223/1048576) (730569/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1283/2048) (73673/1048576) (by norm_num) hx8
  have hc8r : (479320787/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2128243891/2500000000) := cos_encl2 _ (1283/2048) (isub (479320787/625000000) (2128243891/2500000000) (imul_nn (8081056419/10000000000) (8101051737/10000000000) pt74.1 hd8.1 (by norm_num)) (imul_px (-411923827/10000000000) (411923827/10000000000) pt74.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1319798653/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (257281043/400000000) := sin_encl2 _ (1283/2048) (iadd (1319798653/2500000000) (257281043/400000000) (imul_nn (365523431/625000000) (5862845791/10000000000) pt74.2 hd8.1 (by norm_num)) (imul_px (-142295071/2500000000) (142295071/2500000000) pt74.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (479320787/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (2128243891/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1319798653/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (257281043/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (16334459/78125000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (188112037/625000000) := imul_nn (16334459/78125000) (188112037/625000000) hp8 hc8 (by norm_num)
  have hi8 : (1439249709/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2274065547/10000000000) := imul_nn (1439249709/10000000000) (2274065547/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3620409471/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8956973703/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-6066784171/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1311912247/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1119621713/2500000000) (-1357653551/10000000000) hM hS8 (by norm_num)
  have e2 := imul_px (-187377263471/10000000000) (-100855531613/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (16334459/9765625) (188112037/78125000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (-175129264307/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (-19533711107/2500000000) := iadd (-175129264307/10000000000) (-19533711107/2500000000) (iadd (-191855750323/10000000000) (-25553296291/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (55665052703/10000000000) (5532859499/400000000) hT hS8 (by norm_num)
  have f2 := imul_nx (2459835463/10000000000) (6066784171/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (1439249709/1250000000) (2274065547/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (7851436039/2500000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (6217382717/500000000) := isub (7851436039/2500000000) (6217382717/500000000) (isub (12399567133/2500000000) (33965413003/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-188112037/1250000000) (-49003377/625000000) hM hr8 (by norm_num)
  have u2 := imul_nn (4425792803/2000000000) (35118125777/10000000000) hT hi8 (by norm_num)
  have hY := iadd (20624067719/10000000000) (6866814349/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (32146941287/10000000000) (11619967919/2500000000) hT hr8 (by norm_num)
  have v2 := imul_py (-568516387/5000000000) (-6746483/125000000) hM hi8 (by norm_num)
  have hYI := isub (32686659927/10000000000) (952338089/200000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2387951027501/10000000000) (-1182944011019/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (19303602431/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-11230058301/156250000) (-9893248229/200000000) hw hr8 (by norm_num)
  have g2 := imul_nn (0) (1755906289/2000000000) hwi hi8 (by norm_num)
  have hZ := iadd (-11230058301/156250000) (-97176576001/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (145249599/125000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-543035715957/10000000000) (-85127591181/2500000000) hw hi8 (by norm_num)
  have hZI := isub (85127591181/2500000000) (554655683877/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-99891502857/5000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (-93508158287/10000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (696517181/625000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (113781987751/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (93508158287/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_neg (d := (93508158287/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (696517181/625000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (1/2) (5/8) (88951/5760) (1482911/4194304) (93508158287/10000000000) (696517181/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (88951/5760) ≤ t) (h4 : t ≤ (1489/96)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (88951/5760) ≤ t ∧ t ≤ (1489/96) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2r : (3425340825439158573/320000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (516048075927540913/48000000000000000) := imul_nn (3425340825439158573/320000000000000000) (516048075927540913/48000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4635601/1048576) (4684847/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4551/1024) (24623/1048576) (by norm_num) hx2
  have hc2r : (-2874982429/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-302672197/1250000000) := cos_encl2 _ (4551/1024) (isub (-2874982429/10000000000) (-302672197/1250000000) (imul_py (-1324272559/5000000000) (-2647814887/10000000000) pt75.1 hd2.1 (by norm_num)) (imul_nx (-226437311/10000000000) (226437311/10000000000) pt75.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-9705077833/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9578031211/10000000000) := sin_encl2 _ (4551/1024) (iadd (-9705077833/10000000000) (-9578031211/10000000000) (imul_py (-9642883841/10000000000) (-9640225203/10000000000) pt75.2 hd2.1 (by norm_num)) (imul_nx (-7774249/1250000000) (7774249/1250000000) pt75.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2874982429/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-302672197/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-9705077833/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9578031211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2032920051/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-392517181/2500000000) := imul_px (-2032920051/10000000000) (-392517181/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-3431263983/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-388161459/625000000) := imul_px (-3431263983/5000000000) (-388161459/625000000) hp2 hs2 (by norm_num)
  have hS2 : (7967079949/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2107482819/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-3431263983/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-388161459/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3r : (48861330844617075139/2880000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1635833697828139511/96000000000000000) := imul_nn (48861330844617075139/2880000000000000000) (1635833697828139511/96000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (4613071/1048576) (4690993/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4543/1024) (38961/1048576) (by norm_num) hx3
  have hc3r : (-3081310809/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1182203047/5000000000) := cos_encl2 _ (4543/1024) (isub (-3081310809/10000000000) (-1182203047/5000000000) (imul_py (-544759711/2000000000) (-680479587/2500000000) pt76.1 hd3.1 (by norm_num)) (imul_nx (-178756127/5000000000) (178756127/5000000000) pt76.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9723103763/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2378512597/2500000000) := sin_encl2 _ (4543/1024) (iadd (-9723103763/10000000000) (-2378512597/2500000000) (imul_py (-9621898017/10000000000) (-4807628067/5000000000) pt76.2 hd3.1 (by norm_num)) (imul_nx (-50602873/5000000000) (50602873/5000000000) pt76.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-3081310809/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1182203047/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9723103763/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2378512597/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-355799229/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1189929229/10000000000) := imul_px (-355799229/2000000000) (-1189929229/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5613638213/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1197028577/2500000000) := imul_px (-5613638213/10000000000) (-1197028577/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (1547020951/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7240002047/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-12476166179/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-2749674413/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4r : (20552044952648738843/960000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (103209615185442071/4800000000000000) := imul_nn (20552044952648738843/960000000000000000) (103209615185442071/4800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (2682767/1048576) (2781297/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (667/256) (49265/1048576) (by norm_num) hx4
  have hc4r : (-1104617783/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8347470843/10000000000) := cos_encl2 _ (667/256) (isub (-1104617783/1250000000) (-8347470843/10000000000) (imul_py (-8596950739/10000000000) (-268358199/312500000) pt77.1 hd4.1 (by norm_num)) (imul_px (-9599661/400000000) (9599661/400000000) pt77.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4698529511/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5511984281/10000000000) := sin_encl2 _ (667/256) (iadd (4698529511/10000000000) (5511984281/10000000000) (imul_nn (5102438029/10000000000) (5108075763/10000000000) pt77.2 hd4.1 (by norm_num)) (imul_nx (-201954259/5000000000) (201954259/5000000000) pt77.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-1104617783/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8347470843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4698529511/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5511984281/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-2209236093/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-3509677961/10000000000) := imul_px (-2209236093/5000000000) (-3509677961/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (49387191/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1377996399/5000000000) := imul_nn (49387191/250000000) (1377996399/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (884805809/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1865162043/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-10500678539/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4121352427/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp22 rp23 h1 h2
  have hx5r : (47720370582947545939/1920000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (239645305161570011/9600000000000000) := imul_nn (47720370582947545939/1920000000000000000) (239645305161570011/9600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (6296345/1048576) (6410471/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (12409/2048) (57063/1048576) (by norm_num) hx5
  have hc5r : (600910187/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1974175093/2000000000) := cos_encl2 _ (12409/2048) (isub (600910187/625000000) (1974175093/2000000000) (imul_nn (9735500657/10000000000) (48749689/50000000) pt78.1 hd5.1 (by norm_num)) (imul_nx (-24187533/2000000000) (24187533/2000000000) pt78.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-344113553/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-422110979/2500000000) := sin_encl2 _ (12409/2048) (iadd (-344113553/1250000000) (-422110979/2500000000) (imul_py (-2222321513/10000000000) (-2219030827/10000000000) pt78.2 hd5.1 (by norm_num)) (imul_px (-530586911/10000000000) (530586911/10000000000) pt78.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (600910187/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1974175093/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-344113553/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-422110979/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1758098233/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (220719571/500000000) := imul_nn (1758098233/5000000000) (220719571/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-153892319/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-617490419/10000000000) := imul_px (-153892319/1250000000) (-617490419/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1321452021/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4072357753/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-11731817091/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-8860195273/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp25 rp26 h1 h2
  have hx6r : (159378796547221640071/5760000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (533585969936379821/19200000000000000) := imul_nn (159378796547221640071/5760000000000000000) (533585969936379821/19200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (2660355/1048576) (2787325/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (665/256) (63485/1048576) (by norm_num) hx6
  have hc6r : (-8870102237/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8227778881/10000000000) := cos_encl2 _ (665/256) (isub (-8870102237/10000000000) (-8227778881/10000000000) (imul_py (-8556781947/10000000000) (-8541099171/10000000000) pt79.1 hd6.1 (by norm_num)) (imul_px (-31332029/1000000000) (31332029/1000000000) pt79.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (4647536111/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2846572399/5000000000) := sin_encl2 _ (665/256) (iadd (4647536111/10000000000) (2846572399/5000000000) (imul_nn (5165598037/10000000000) (646885359/1250000000) pt79.2 hd6.1 (by norm_num)) (imul_nx (-259030963/5000000000) (259030963/5000000000) pt79.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-8870102237/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8227778881/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (4647536111/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2846572399/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-226325329/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2684960343/10000000000) := imul_px (-226325329/625000000) (-2684960343/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1516624393/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (464843479/2000000000) := imul_nn (1516624393/10000000000) (464843479/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (83230141/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5459755163/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5107596349/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3267988939/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp28 rp29 h1 h2
  have hx7r : (173090653668536066429/5760000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (241455017662057313/8000000000000000) := imul_nn (173090653668536066429/5760000000000000000) (241455017662057313/8000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (5156535/1048576) (5294409/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (5103/1024) (68937/1048576) (by norm_num) hx7
  have hc7r : (50945441/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (827620181/2500000000) := cos_encl2 _ (5103/1024) (isub (50945441/250000000) (827620181/2500000000) (imul_nn (2671256503/10000000000) (2677041861/10000000000) pt80.1 hd7.1 (by norm_num)) (imul_nx (-633438863/10000000000) (633438863/10000000000) pt80.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-9811009473/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9438191329/10000000000) := sin_encl2 _ (5103/1024) (iadd (-9811009473/10000000000) (-9438191329/10000000000) (imul_py (-1927002303/2000000000) (-9614189287/10000000000) pt80.2 hd7.1 (by norm_num)) (imul_px (-87998979/5000000000) (87998979/5000000000) pt80.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (50945441/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (827620181/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-9811009473/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9438191329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (120783833/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (39101393/312500000) := imul_nn (120783833/2000000000) (39101393/312500000) hp7 hc7 (by norm_num)
  have hi7 : (-3708214427/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-174816447/625000000) := imul_px (-3708214427/10000000000) (-174816447/625000000) hp7 hs7 (by norm_num)
  have hS7 : (453704397/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6710999739/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-111387257/80000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-933304103/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp31 rp32 h1 h2
  have hx8r : (184968404573879922851/5760000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (3096288455562602503/96000000000000000) := imul_nn (184968404573879922851/5760000000000000000) (3096288455562602503/96000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 5 (45655/65536) (54889/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (1571/2048) (4617/65536) (by norm_num) hx8
  have hc8r : (6692516947/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3844143521/5000000000) := cos_encl2 _ (1571/2048) (isub (6692516947/10000000000) (3844143521/5000000000) (imul_nn (3590734549/5000000000) (7199334891/10000000000) pt81.1 hd8.1 (by norm_num)) (imul_px (-488952151/10000000000) (488952151/10000000000) pt81.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1604003851/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7447622529/10000000000) := sin_encl2 _ (1571/2048) (iadd (1604003851/2500000000) (7447622529/10000000000) (imul_nn (6923207317/10000000000) (867553827/1250000000) pt81.2 hd8.1 (by norm_num)) (imul_px (-507191913/10000000000) (507191913/10000000000) pt81.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (6692516947/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (3844143521/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1604003851/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7447622529/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (364911839/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2718221051/10000000000) := imul_nn (364911839/2000000000) (2718221051/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (437294369/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1316566631/5000000000) := imul_nn (437294369/2500000000) (1316566631/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (204654059/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (942922079/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-12174229649/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-837488471/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-942922079/2000000000) (-767452721/5000000000) hM hS8 (by norm_num)
  have e2 := imul_px (-47206843613/2500000000) (-103465884699/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (364911839/250000000) (2718221051/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (-178945511287/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (-83255021733/10000000000) := iadd (-178945511287/10000000000) (-83255021733/10000000000) (iadd (-193541984847/10000000000) (-105000790141/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (63208969451/10000000000) (29250228659/2000000000) hT hS8 (by norm_num)
  have f2 := imul_nx (2512465413/10000000000) (243484593/400000000) hM hI8 (by norm_num)
  have f3 := icmul (437294369/312500000) (1316566631/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (3605678853/1000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (64872629037/5000000000) := isub (3605678853/1000000000) (64872629037/5000000000) (isub (28560927313/5000000000) (71869338941/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-679555263/5000000000) (-342104849/5000000000) hM hr8 (by norm_num)
  have u2 := imul_nn (27012341261/10000000000) (40840994033/10000000000) hT hi8 (by norm_num)
  have hY := iadd (5130646147/2000000000) (8031356867/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (28176452249/10000000000) (21080370547/5000000000) hT hr8 (by norm_num)
  have v2 := imul_py (-1316566631/10000000000) (-655941553/10000000000) hM hi8 (by norm_num)
  have hYI := isub (14416196901/5000000000) (1739092309/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2408855251737/10000000000) (-954680411/4000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (38776041667/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-654780105409/10000000000) (-27216733159/625000000) hw hr8 (by norm_num)
  have g2 := imul_nn (0) (10210248509/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (-654780105409/10000000000) (-85051496407/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (5270092637/5000000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-63428368867/1000000000) (-104369091981/2500000000) hw hi8 (by norm_num)
  have hZI := isub (104369091981/2500000000) (80602984243/1250000000) g3 g4 (by norm_num)
  have hPR2 : (-102922264777/5000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (-100511402537/10000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1166677927/625000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (122045976527/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (100511402537/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_neg (d := (100511402537/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (1166677927/625000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (1/2) (5/8) (1489/96) (1482911/4194304) (100511402537/10000000000) (1166677927/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (44281/2880) ≤ t) (h4 : t ≤ (1489/96)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (44281/2880) ≤ t ∧ t ≤ (1489/96) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2r : (1705180572351872163/160000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (516048075927540913/48000000000000000) := imul_nn (1705180572351872163/160000000000000000) (516048075927540913/48000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4586449/1048576) (4684847/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4527/1024) (49199/1048576) (by norm_num) hx2
  have hc2r : (-3323207951/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-484246593/2000000000) := cos_encl2 _ (4527/1024) (isub (-3323207951/10000000000) (-484246593/2000000000) (imul_py (-1436901053/5000000000) (-287063881/1000000000) pt82.1 hd2.1 (by norm_num)) (imul_nx (-89881169/2000000000) (89881169/2000000000) pt82.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-4856502079/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9432784563/10000000000) := sin_encl2 _ (4527/1024) (iadd (-4856502079/5000000000) (-9432784563/10000000000) (imul_py (-598635367/625000000) (-9567622849/10000000000) pt82.2 hd2.1 (by norm_num)) (imul_nx (-67419143/5000000000) (67419143/5000000000) pt82.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3323207951/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-484246593/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-4856502079/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9432784563/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2154834223/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1439673399/10000000000) := imul_px (-2154834223/10000000000) (-1439673399/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-6298105347/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2804382977/5000000000) := imul_px (-6298105347/10000000000) (-2804382977/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7845165777/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8560326601/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-6298105347/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2804382977/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp51 rp52 h1 h2
  have hx3r : (24323825377235654509/1440000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1635833697828139511/96000000000000000) := imul_nn (24323825377235654509/1440000000000000000) (1635833697828139511/96000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (4535273/1048576) (4690967/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4505/1024) (77847/1048576) (by norm_num) hx3
  have hc3r : (-118288939/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2364076917/10000000000) := cos_encl2 _ (4505/1024) (isub (-118288939/312500000) (-2364076917/10000000000) (imul_py (-1539451983/5000000000) (-3070418999/10000000000) pt83.1 hd3.1 (by norm_num)) (imul_nx (-353171041/5000000000) (353171041/5000000000) pt83.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1948559653/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1157427341/1250000000) := sin_encl2 _ (4505/1024) (iadd (-1948559653/2000000000) (-1157427341/1250000000) (imul_py (-9514218327/10000000000) (-4743999333/5000000000) pt83.2 hd3.1 (by norm_num)) (imul_nx (-114289969/5000000000) (114289969/5000000000) pt83.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-118288939/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2364076917/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1948559653/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1157427341/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-952496611/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-129637467/1250000000) := imul_px (-952496611/5000000000) (-129637467/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (-4903238631/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2031012751/5000000000) := imul_px (-4903238631/10000000000) (-2031012751/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1188034511/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1504645373/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-5600671989/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-302212233/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp54 rp55 h1 h2
  have hx4r : (10231083434118096533/480000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (103209615185442071/4800000000000000) := imul_nn (10231083434118096533/480000000000000000) (103209615185442071/4800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (2584463/1048576) (2781297/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (655/256) (98417/1048576) (by norm_num) hx4
  have hc4r : (-88648693/100000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3897334243/5000000000) := cos_encl2 _ (655/256) (isub (-88648693/100000000) (-3897334243/5000000000) (imul_py (-8348154201/10000000000) (-1662276717/2000000000) pt84.1 hd4.1 (by norm_num)) (imul_px (-516715099/10000000000) (516715099/10000000000) pt84.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (939502287/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6288838493/10000000000) := sin_encl2 _ (655/256) (iadd (939502287/2000000000) (6288838493/10000000000) (imul_nn (1370262633/2500000000) (1376324849/2500000000) pt84.2 hd4.1 (by norm_num)) (imul_nx (-783539097/10000000000) (783539097/10000000000) pt84.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-88648693/100000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3897334243/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (939502287/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (6288838493/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-465902473/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-2755830263/10000000000) := imul_px (-465902473/1250000000) (-2755830263/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (830410183/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2644131849/10000000000) := imul_nn (830410183/5000000000) (2644131849/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2212952771/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2383698301/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2385130903/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-7026659607/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5r : (23755840066817689309/960000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (239645305161570011/9600000000000000) := imul_nn (23755840066817689309/960000000000000000) (239645305161570011/9600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3091259/524288) (3205317/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6149/1024) (57029/524288) (by norm_num) hx5
  have hc5r : (9259520189/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4957030161/5000000000) := cos_encl2 _ (6149/1024) (isub (9259520189/10000000000) (4957030161/5000000000) (imul_nn (1194793603/1250000000) (9615231687/10000000000) pt85.1 hd5.1 (by norm_num)) (imul_nx (-59765727/2000000000) (59765727/2000000000) pt85.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1896563769/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-168509713/1000000000) := sin_encl2 _ (6149/1024) (iadd (-1896563769/5000000000) (-168509713/1000000000) (imul_py (-549447709/2000000000) (-2730986123/10000000000) pt85.2 hd5.1 (by norm_num)) (imul_px (-1045888993/10000000000) (1045888993/10000000000) pt85.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (9259520189/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4957030161/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1896563769/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-168509713/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (553848169/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (906432573/2500000000) := imul_nn (553848169/2000000000) (906432573/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1387207357/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-31497581/625000000) := imul_px (-1387207357/10000000000) (-31497581/625000000) hp5 hs5 (by norm_num)
  have hS5 : (311387101/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4196563447/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-10927730969/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-7530620903/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp60 rp61 h1 h2
  have hx6r : (79340901056846145001/2880000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (533585969936379821/19200000000000000) := imul_nn (79340901056846145001/2880000000000000000) (533585969936379821/19200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (2533379/1048576) (2787325/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1299/512) (126973/1048576) (by norm_num) hx6
  have hc6r : (-1783232623/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3739715589/5000000000) := cos_encl2 _ (1299/512) (isub (-1783232623/2000000000) (-3739715589/5000000000) (imul_py (-4113979397/5000000000) (-8167635499/10000000000) pt86.1 hd6.1 (by norm_num)) (imul_px (-688204321/10000000000) (688204321/10000000000) pt86.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (4645371477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1335940161/2000000000) := sin_encl2 _ (1299/512) (iadd (4645371477/10000000000) (1335940161/2000000000) (imul_nn (2820851161/5000000000) (142084249/250000000) pt86.2 hd6.1 (by norm_num)) (imul_nx (-199266169/2000000000) (199266169/2000000000) pt86.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1783232623/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3739715589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (4645371477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1335940161/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-290960253/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1950989207/10000000000) := imul_px (-290960253/1000000000) (-1950989207/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (121173247/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2179780037/10000000000) := imul_nn (121173247/1000000000) (2179780037/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1036295543/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6442137687/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-9715998499/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2675420433/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp63 rp64 h1 h2
  have hx7r : (86166847310276956499/2880000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (241455017662057313/8000000000000000) := imul_nn (86166847310276956499/2880000000000000000) (241455017662057313/8000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (5018295/1048576) (5294409/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (10071/2048) (138057/1048576) (by norm_num) hx7
  have hc7r : (5839157/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3325588339/10000000000) := cos_encl2 _ (10071/2048) (isub (5839157/80000000) (3325588339/10000000000) (imul_nn (1009457823/5000000000) (1018283659/5000000000) pt87.1 hd7.1 (by norm_num)) (imul_nx (-1289021021/10000000000) (1289021021/10000000000) pt87.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-100585609/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9437429061/10000000000) := sin_encl2 _ (10071/2048) (iadd (-100585609/100000000) (-9437429061/10000000000) (imul_py (-2447605891/2500000000) (-9705566397/10000000000) pt87.2 hd7.1 (by norm_num)) (imul_px (-33517167/1250000000) (33517167/1250000000) pt87.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (5839157/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (3325588339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-100585609/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9437429061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (33920821/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (985558529/10000000000) := imul_nn (33920821/2000000000) (985558529/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-2980916299/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2192955881/10000000000) := imul_px (-2980916299/10000000000) (-2192955881/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2242195191/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (928462027/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6348457399/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-7543796747/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-2785386081/10000000000) (-560548797/10000000000) hM hS7 (by norm_num)
  have e2 := imul_px (-196934438899/10000000000) (-57994247179/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (237445747/2000000000) (6898909703/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (-39706519249/2000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (-27412533363/2500000000) := iadd (-39706519249/2000000000) (-27412533363/2500000000) (iadd (-9985991249/500000000) (-23309808631/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (34474529601/10000000000) (7200416449/625000000) hT hS7 (by norm_num)
  have f2 := imul_nx (942974593/5000000000) (95226861/200000000) hM hI7 (by norm_num)
  have f3 := icmul (-20866414093/10000000000) (-15350691167/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (22531938859/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (134187128091/10000000000) := isub (22531938859/5000000000) (134187128091/10000000000) (isub (29713186551/10000000000) (56660356999/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-369584449/10000000000) (-21200513/5000000000) hM hr7 (by norm_num)
  have u2 := imul_px (-23117626923/5000000000) (-33717458113/10000000000) hT hi7 (by norm_num)
  have hY := iadd (-9320967659/2000000000) (-33759859139/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (651930501/2500000000) (3057284687/2000000000) hT hr7 (by norm_num)
  have v2 := imul_nx (54823897/1000000000) (1117843613/10000000000) hM hi7 (by norm_num)
  have hYI := isub (1489878391/10000000000) (2947636893/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2408542751737/10000000000) (-1182787761019/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (7687673611/2000000000) (38776041667/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-29671998143/1250000000) (-20060565961/5000000000) hw hr7 (by norm_num)
  have g2 := imul_px (-5779406731/2500000000) (-526835283/625000000) hwi hi7 (by norm_num)
  have hZ := iadd (-65123403017/2500000000) (-971009929/200000000) g1 g2 (by norm_num)
  have g3 := imul_nn (651930501/10000000000) (3821605859/5000000000) hwi hr7 (by norm_num)
  have g4 := imul_nx (5187602753/100000000) (14359328691/200000000) hw hi7 (by norm_num)
  have hZI := isub (-717314504049/10000000000) (-255558531791/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-92376890553/5000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (-21731424101/2500000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (29155327103/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (127357461949/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (21731424101/2500000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_neg (d := (21731424101/2500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (29155327103/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (5/8) (3/4) (1489/96) (4972031/16777216) (21731424101/2500000000) (29155327103/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (10973/720) ≤ t) (h4 : t ≤ (44281/2880)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (10973/720) ≤ t ∧ t ≤ (44281/2880) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp88 rp89 h1 h2
  have hx2r : (422550222904114479/40000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (15346625151207145177/1440000000000000000) := imul_nn (422550222904114479/40000000000000000) (15346625151207145177/1440000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1122003/262144) (1146669/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (4431/1024) (12333/262144) (by norm_num) hx2
  have hc2r : (-2096902907/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-20735479/62500000) := cos_encl2 _ (4431/1024) (isub (-2096902907/5000000000) (-20735479/62500000) (imul_py (-3757820607/10000000000) (-3753661847/10000000000) pt47.1 hd2.1 (by norm_num)) (imul_nx (-435985207/10000000000) (435985207/10000000000) pt47.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1180484199/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4540015969/5000000000) := sin_encl2 _ (4431/1024) (iadd (-1180484199/1250000000) (-4540015969/5000000000) (imul_py (-4633540339/5000000000) (-2314206213/2500000000) pt47.2 hd2.1 (by norm_num)) (imul_nx (-88396457/5000000000) (88396457/5000000000) pt47.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2096902907/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-20735479/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1180484199/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4540015969/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2493652527/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1808975443/10000000000) := imul_px (-2493652527/10000000000) (-1808975443/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-701920293/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1237730239/2500000000) := imul_px (-701920293/1250000000) (-1237730239/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (7506347473/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8191024557/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-701920293/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1237730239/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp90 rp91 h1 h2
  have hx3r : (6027536321772472097/360000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (48647650754551944719/2880000000000000000) := imul_nn (6027536321772472097/360000000000000000) (48647650754551944719/2880000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2189833/524288) (2267639/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4353/1024) (38903/524288) (by norm_num) hx3
  have hc3r : (-1279137963/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3775456989/10000000000) := cos_encl2 _ (4353/1024) (isub (-1279137963/2500000000) (-3775456989/10000000000) (imul_py (-4452132643/10000000000) (-2219938099/5000000000) pt50.1 hd3.1 (by norm_num)) (imul_nx (-664419209/10000000000) (664419209/10000000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2321150233/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1074904983/1250000000) := sin_encl2 _ (4353/1024) (iadd (-2321150233/2500000000) (-1074904983/1250000000) (imul_py (-4477122819/5000000000) (-4464797579/5000000000) pt50.2 hd3.1 (by norm_num)) (imul_nx (-165177647/5000000000) (165177647/5000000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1279137963/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3775456989/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2321150233/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1074904983/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2244587791/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-360934397/2500000000) := imul_px (-2244587791/10000000000) (-360934397/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-4073075481/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-3288355783/10000000000) := imul_px (-4073075481/10000000000) (-3288355783/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2630879841/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6747286969/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-387537513/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-8239276739/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp92 rp93 h1 h2
  have hx4r : (2535301337426387689/120000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3069325030239462959/144000000000000000) := imul_nn (2535301337426387689/120000000000000000) (3069325030239462959/144000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1194303/524288) (1292481/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (4857/2048) (49089/524288) (by norm_num) hx4
  have hc4r : (-391541509/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6495767657/10000000000) := cos_encl2 _ (4857/2048) (isub (-391541509/500000000) (-6495767657/10000000000) (imul_py (-28716131/40000000) (-7147565087/10000000000) pt53.1 hd4.1 (by norm_num)) (imul_px (-65179743/1000000000) (65179743/1000000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (6258743133/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (954200039/1250000000) := sin_encl2 _ (4857/2048) (iadd (6258743133/10000000000) (954200039/1250000000) (imul_nn (17327287/25000000) (1392285729/2000000000) pt53.2 hd4.1 (by norm_num)) (imul_nx (-672171667/10000000000) (672171667/10000000000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-391541509/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6495767657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (6258743133/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (954200039/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-2768617681/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-965601221/5000000000) := imul_px (-2768617681/10000000000) (-965601221/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (93036733/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (539777273/2000000000) := imul_nn (93036733/500000000) (539777273/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2493142001/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4816084527/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1565540633/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2770195187/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp94 rp95 h1 h2
  have hx5r : (5886787404376380497/240000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (7126752020053379219/288000000000000000) := imul_nn (5886787404376380497/240000000000000000) (7126752020053379219/288000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1488643/262144) (1545725/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (11853/2048) (28541/262144) (by norm_num) hx5
  have hc5r : (8227000691/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2328662247/2500000000) := cos_encl2 _ (11853/2048) (isub (8227000691/10000000000) (2328662247/2500000000) (imul_nn (8744755627/10000000000) (2199223513/2500000000) pt56.1 hd5.1 (by norm_num)) (imul_nx (-64719367/1250000000) (64719367/1250000000) pt56.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2856625547/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3769537223/10000000000) := sin_encl2 _ (11853/2048) (iadd (-2856625547/5000000000) (-3769537223/10000000000) (imul_py (-4755486837/10000000000) (-118182537/250000000) pt56.2 hd5.1 (by norm_num)) (imul_px (-957764257/10000000000) (957764257/10000000000) pt56.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (8227000691/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2328662247/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2856625547/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3769537223/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (2012067399/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2785730969/10000000000) := imul_nn (2012067399/10000000000) (2785730969/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-106791333/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-921911063/10000000000) := imul_px (-106791333/625000000) (-921911063/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (22526047/50000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (950226937/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-9536364493/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-6462301437/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp96 rp97 h1 h2
  have hx6r : (19660976655829198733/720000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (15868180211385382709/576000000000000000) := imul_nn (19660976655829198733/720000000000000000) (15868180211385382709/576000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (569945/262144) (633511/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (4701/2048) (31783/262144) (by norm_num) hx6
  have hc6r : (-942034181/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5671935071/10000000000) := cos_encl2 _ (4701/2048) (isub (-942034181/1250000000) (-5671935071/10000000000) (imul_py (-828557931/1250000000) (-6579745071/10000000000) pt59.1 hd6.1 (by norm_num)) (imul_px (-90781/1000000) (90781/1000000) pt59.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (6628870273/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (829120613/1000000000) := sin_encl2 _ (4701/2048) (iadd (6628870273/10000000000) (829120613/1000000000) (imul_nn (7432521907/10000000000) (116993039/156250000) pt59.2 hd6.1 (by norm_num)) (imul_nx (-401825817/5000000000) (401825817/5000000000) pt59.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-942034181/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5671935071/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (6628870273/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (829120613/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-393163721/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-236525809/2000000000) := imul_px (-393163721/2000000000) (-236525809/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (276431039/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (13517131/62500000) := imul_nn (276431039/2000000000) (13517131/62500000) hp6 hs6 (by norm_num)
  have hS6 : (507878159/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6419186451/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4077104649/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-4299560477/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-1604796613/10000000000) (-317423849/10000000000) hM hS6 (by norm_num)
  have e2 := imul_px (-1567172491/125000000) (-65526495991/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-1179491163/1000000000) (-709577427/1000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (-138773507523/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (-7293969411/1000000000) := iadd (-138773507523/10000000000) (-7293969411/1000000000) (iadd (-126978595893/10000000000) (-411524499/62500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19350510551/5000000000) (98697220569/10000000000) hT hS6 (by norm_num)
  have f2 := imul_nx (537445059/10000000000) (81542093/400000000) hM hI6 (by norm_num)
  have f3 := icmul (829293117/1000000000) (40551393/31250000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (23686023017/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (4493342217/500000000) := isub (23686023017/10000000000) (4493342217/500000000) (isub (36662468777/10000000000) (9815977551/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (14782863/1000000000) (122863663/2500000000) hM hr6 (by norm_num)
  have u2 := imul_nn (21064429103/10000000000) (8313223303/2500000000) hT hi6 (by norm_num)
  have hY := iadd (21212257733/10000000000) (4218043483/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7556285907/2500000000) (-18023595153/10000000000) hT hr6 (by norm_num)
  have v2 := imul_py (-13517131/250000000) (-172769399/10000000000) hM hi6 (by norm_num)
  have hYI := isub (-30052374229/10000000000) (-17482909913/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-7/32) (-3/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2366200522039/10000000000) (-1161799083719/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (9525173611/1250000000) (115315104167/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (68698867043/2500000000) (465152100939/10000000000) hw hr6 (by norm_num)
  have g2 := imul_nn (10532214551/10000000000) (24939669909/10000000000) hwi hi6 (by norm_num)
  have hZ := iadd (285327682723/10000000000) (15315367839/312500000) g1 g2 (by norm_num)
  have g3 := imul_px (-22668857721/10000000000) (-1126474697/1250000000) hwi hr6 (by norm_num)
  have g4 := imul_py (-511747878859/10000000000) (-321157327821/10000000000) hw hi6 (by norm_num)
  have hZI := isub (2984884701/100000000) (502736081283/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-151682796973/10000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (-3069559713/400000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (571455487/156250000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (111875477029/10000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3069559713/400000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_neg (d := (3069559713/400000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (571455487/156250000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (3/4) (7/8) (44281/2880) (547037/2097152) (3069559713/400000000) (571455487/156250000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

end RB2_H1_c6
end EM

#print axioms EM.RB2_H1_c6.tile0
#print axioms EM.RB2_H1_c6.tile1
#print axioms EM.RB2_H1_c6.tile2
#print axioms EM.RB2_H1_c6.tile3
#print axioms EM.RB2_H1_c6.tile4
#print axioms EM.RB2_H1_c6.tile5
#print axioms EM.RB2_H1_c6.tile6
#print axioms EM.RB2_H1_c6.tile7
