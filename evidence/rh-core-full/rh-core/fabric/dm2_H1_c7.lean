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
namespace RB2_H1_c7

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

theorem pt0 : ((-3757820607/10000000000) ≤ Real.cos (4431/1024) ∧ Real.cos (4431/1024) ≤ (-1878910303/5000000000)) ∧ ((-4633540339/5000000000) ≤ Real.sin (4431/1024) ∧ Real.sin (4431/1024) ≤ (-9267080677/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 8 8 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 7 8 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4452132643/10000000000) ≤ Real.cos (4353/1024) ∧ Real.cos (4353/1024) ≤ (-2226066321/5000000000)) ∧ ((-4477122819/5000000000) ≤ Real.sin (4353/1024) ∧ Real.sin (4353/1024) ≤ (-8954245637/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 8 8 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (6415625/16777216) :=
  rpow_hi 3 (by norm_num) (7/8) 7 8 (6415625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-28716131/40000000) ≤ Real.cos (4857/2048) ∧ Real.cos (4857/2048) ≤ (-7179032749/10000000000)) ∧ ((1740357161/2500000000) ≤ Real.sin (4857/2048) ∧ Real.sin (4857/2048) ≤ (1392285729/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 8 8 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (4987899/16777216) :=
  rpow_hi 4 (by norm_num) (7/8) 7 8 (4987899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((8796894051/10000000000) ≤ Real.cos (11853/2048) ∧ Real.cos (11853/2048) ≤ (2199223513/2500000000)) ∧ ((-4755486837/10000000000) ≤ Real.sin (11853/2048) ∧ Real.sin (11853/2048) ≤ (-1188871709/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 8 8 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1025797/4194304) :=
  rpow_hi 5 (by norm_num) (7/8) 7 8 (1025797/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-1436901053/5000000000) ≤ Real.cos (4527/1024) ∧ Real.cos (4527/1024) ≤ (-574760421/2000000000)) ∧ ((-598635367/625000000) ≤ Real.sin (4527/1024) ∧ Real.sin (4527/1024) ≤ (-9578165871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1539451983/5000000000) ≤ Real.cos (4505/1024) ∧ Real.cos (4505/1024) ≤ (-615780793/2000000000)) ∧ ((-9514218327/10000000000) ≤ Real.sin (4505/1024) ∧ Real.sin (4505/1024) ≤ (-4757109163/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 4 4 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 3 4 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-8348154201/10000000000) ≤ Real.cos (655/256) ∧ Real.cos (655/256) ≤ (-41740771/50000000)) ∧ ((1101059879/2000000000) ≤ Real.sin (655/256) ∧ Real.sin (655/256) ≤ (1376324849/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 4 4 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 3 4 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((4807615843/5000000000) ≤ Real.cos (6149/1024) ∧ Real.cos (6149/1024) ≤ (9615231687/10000000000)) ∧ ((-549447709/2000000000) ≤ Real.sin (6149/1024) ∧ Real.sin (6149/1024) ≤ (-171702409/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 4 4 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 3 4 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-4113979397/5000000000) ≤ Real.cos (1299/512) ∧ Real.cos (1299/512) ≤ (-8227958793/10000000000)) ∧ ((5683369959/10000000000) ≤ Real.sin (1299/512) ∧ Real.sin (1299/512) ≤ (142084249/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 4 4 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 3 4 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-245568009/1250000000) ≤ Real.cos (4623/1024) ∧ Real.cos (4623/1024) ≤ (-1964544071/10000000000)) ∧ ((-9805129607/10000000000) ≤ Real.sin (4623/1024) ∧ Real.sin (4623/1024) ≤ (-4902564803/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 5 8 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 4 8 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-81898007/500000000) ≤ Real.cos (4657/1024) ∧ Real.cos (4657/1024) ≤ (-1637960139/10000000000)) ∧ ((-98649423/100000000) ≤ Real.sin (4657/1024) ∧ Real.sin (4657/1024) ≤ (-9864942299/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 5 8 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 4 8 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4614022337/5000000000) ≤ Real.cos (703/256) ∧ Real.cos (703/256) ≤ (-9228044673/10000000000)) ∧ ((3852686271/10000000000) ≤ Real.sin (703/256) ∧ Real.sin (703/256) ≤ (60198223/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 5 8 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 4 8 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((9981390197/10000000000) ≤ Real.cos (12743/2048) ∧ Real.cos (12743/2048) ≤ (4990695099/5000000000)) ∧ ((-609794831/10000000000) ≤ Real.sin (12743/2048) ∧ Real.sin (12743/2048) ≤ (-60979483/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 5 8 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 4 8 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-584428509/625000000) ≤ Real.cos (1423/512) ∧ Real.cos (1423/512) ≤ (-9350856143/10000000000)) ∧ ((3544219149/10000000000) ≤ Real.sin (1423/512) ∧ Real.sin (1423/512) ≤ (70884383/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 5 8 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 4 8 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((4513477303/10000000000) ≤ Real.cos (5305/1024) ∧ Real.cos (5305/1024) ≤ (564184663/1250000000)) ∧ ((-2230870383/2500000000) ≤ Real.sin (5305/1024) ∧ Real.sin (5305/1024) ≤ (-8923481531/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 5 8 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 4 8 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((5590646601/10000000000) ≤ Real.cos (1001/1024) ∧ Real.cos (1001/1024) ≤ (2795323301/5000000000)) ∧ ((8291240593/10000000000) ≤ Real.sin (1001/1024) ∧ Real.sin (1001/1024) ≤ (4145620297/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 5 8 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 4 8 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4731679867/5000000000) ≤ Real.cos (45/16) ∧ Real.cos (45/16) ≤ (-9463359733/10000000000)) ∧ ((3231845069/10000000000) ≤ Real.sin (45/16) ∧ Real.sin (45/16) ≤ (323184507/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 5 8 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 4 8 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 6 8 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 5 8 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 6 8 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 5 8 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 6 8 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 5 8 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 6 8 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 5 8 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 6 8 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 5 8 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt61 : ((-1038032181/10000000000) ≤ Real.cos (4719/1024) ∧ Real.cos (4719/1024) ≤ (-51901609/500000000)) ∧ ((-621623659/625000000) ≤ Real.sin (4719/1024) ∧ Real.sin (4719/1024) ≤ (-9945978543/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((-5031007/312500000) ≤ Real.cos (4809/1024) ∧ Real.cos (4809/1024) ≤ (-160992223/10000000000)) ∧ ((-1249837999/1250000000) ≤ Real.sin (4809/1024) ∧ Real.sin (4809/1024) ≤ (-9998703991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-611465723/625000000) ≤ Real.cos (6007/2048) ∧ Real.cos (6007/2048) ≤ (-9783451567/10000000000)) ∧ ((1034900409/5000000000) ≤ Real.sin (6007/2048) ∧ Real.sin (6007/2048) ≤ (2069800819/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((4939088919/5000000000) ≤ Real.cos (5/32) ∧ Real.cos (5/32) ≤ (9878177839/10000000000)) ∧ ((1556149927/10000000000) ≤ Real.sin (5/32) ∧ Real.sin (5/32) ≤ (194518741/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((-4963685219/5000000000) ≤ Real.cos (6187/2048) ∧ Real.cos (6187/2048) ≤ (-9927370437/10000000000)) ∧ ((1203044557/10000000000) ≤ Real.sin (6187/2048) ∧ Real.sin (6187/2048) ≤ (601522279/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((6675924341/10000000000) ≤ Real.cos (2787/512) ∧ Real.cos (2787/512) ≤ (3337962171/5000000000)) ∧ ((-7445269249/10000000000) ≤ Real.sin (2787/512) ∧ Real.sin (2787/512) ≤ (-29083083/39062500)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-751469501/5000000000) ≤ Real.cos (4671/1024) ∧ Real.cos (4671/1024) ≤ (-1502939001/10000000000)) ∧ ((-79091309/80000000) ≤ Real.sin (4671/1024) ∧ Real.sin (4671/1024) ≤ (-1235801703/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((-225489807/2500000000) ≤ Real.cos (4733/1024) ∧ Real.cos (4733/1024) ≤ (-901959227/10000000000)) ∧ ((-9959240411/10000000000) ≤ Real.sin (4733/1024) ∧ Real.sin (4733/1024) ≤ (-995924041/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-9548181921/10000000000) ≤ Real.cos (727/256) ∧ Real.cos (727/256) ≤ (-59676137/62500000)) ∧ ((742976363/2500000000) ≤ Real.sin (727/256) ∧ Real.sin (727/256) ≤ (2971905453/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((9988544799/10000000000) ≤ Real.cos (6483/1024) ∧ Real.cos (6483/1024) ≤ (12485681/12500000)) ∧ ((119627751/2500000000) ≤ Real.sin (6483/1024) ∧ Real.sin (6483/1024) ≤ (95702201/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-9710515479/10000000000) ≤ Real.cos (1485/512) ∧ Real.cos (1485/512) ≤ (-4855257739/5000000000)) ∧ ((149293769/625000000) ≤ Real.sin (1485/512) ∧ Real.sin (1485/512) ≤ (477740061/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-13410773/1250000000) ≤ Real.cos (9629/2048) ∧ Real.cos (9629/2048) ≤ (-107286183/10000000000)) ∧ ((-2499856117/2500000000) ≤ Real.sin (9629/2048) ∧ Real.sin (9629/2048) ≤ (-9999424467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 3 4 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 2 4 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((329879109/2500000000) ≤ Real.cos (4961/1024) ∧ Real.cos (4961/1024) ≤ (1319516437/10000000000)) ∧ ((-1982512309/2000000000) ≤ Real.sin (4961/1024) ∧ Real.sin (4961/1024) ≤ (-1239070193/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 3 4 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 2 4 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-2499449443/2500000000) ≤ Real.cos (6391/2048) ∧ Real.cos (6391/2048) ≤ (-9997797771/10000000000)) ∧ ((209856441/10000000000) ≤ Real.sin (6391/2048) ∧ Real.sin (6391/2048) ≤ (104928221/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 3 4 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 2 4 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((4655215777/5000000000) ≤ Real.cos (765/2048) ∧ Real.cos (765/2048) ≤ (1862086311/2000000000)) ∧ ((3649090883/10000000000) ≤ Real.sin (765/2048) ∧ Real.sin (765/2048) ≤ (912272721/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 3 4 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 2 4 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-4963084623/5000000000) ≤ Real.cos (6683/2048) ∧ Real.cos (6683/2048) ≤ (-1985233849/2000000000)) ∧ ((-1212915543/10000000000) ≤ Real.sin (6683/2048) ∧ Real.sin (6683/2048) ≤ (-606457771/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 3 4 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 2 4 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((4190158467/5000000000) ≤ Real.cos (5843/1024) ∧ Real.cos (5843/1024) ≤ (1676063387/2000000000)) ∧ ((-2728107773/5000000000) ≤ Real.sin (5843/1024) ∧ Real.sin (5843/1024) ≤ (-1091243109/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 3 4 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 2 4 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((19830313/625000000) ≤ Real.cos (197/128) ∧ Real.cos (197/128) ≤ (317285009/10000000000)) ∧ ((9994965243/10000000000) ≤ Real.sin (197/128) ∧ Real.sin (197/128) ≤ (2498741311/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 3 4 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 2 4 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-9653097973/10000000000) ≤ Real.cos (6975/2048) ∧ Real.cos (6975/2048) ≤ (-2413274493/2500000000)) ∧ ((-2611072489/10000000000) ≤ Real.sin (6975/2048) ∧ Real.sin (6975/2048) ≤ (-326384061/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 3 4 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 2 4 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (10973/720) ≤ t) (h4 : t ≤ (44281/2880)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (10973/720) ≤ t ∧ t ≤ (44281/2880) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (422550222904114479/40000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (15346625151207145177/1440000000000000000) := imul_nn (422550222904114479/40000000000000000) (15346625151207145177/1440000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1122003/262144) (1146669/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (4431/1024) (12333/262144) (by norm_num) hx2
  have hc2r : (-2096902907/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-20735479/62500000) := cos_encl2 _ (4431/1024) (isub (-2096902907/5000000000) (-20735479/62500000) (imul_py (-3757820607/10000000000) (-3753661847/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-435985207/10000000000) (435985207/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1180484199/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4540015969/5000000000) := sin_encl2 _ (4431/1024) (iadd (-1180484199/1250000000) (-4540015969/5000000000) (imul_py (-4633540339/5000000000) (-2314206213/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-88396457/5000000000) (88396457/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2096902907/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-20735479/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1180484199/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4540015969/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2286689363/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-414709481/2500000000) := imul_px (-2286689363/10000000000) (-414709481/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-5149309777/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2270007443/5000000000) := imul_px (-5149309777/10000000000) (-2270007443/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7713310637/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2085290519/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5149309777/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2270007443/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (6027536321772472097/360000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (48647650754551944719/2880000000000000000) := imul_nn (6027536321772472097/360000000000000000) (48647650754551944719/2880000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2189833/524288) (2267639/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4353/1024) (38903/524288) (by norm_num) hx3
  have hc3r : (-1279137963/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3775456989/10000000000) := cos_encl2 _ (4353/1024) (isub (-1279137963/2500000000) (-3775456989/10000000000) (imul_py (-4452132643/10000000000) (-2219938099/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-664419209/10000000000) (664419209/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2321150233/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1074904983/1250000000) := sin_encl2 _ (4353/1024) (iadd (-2321150233/2500000000) (-1074904983/1250000000) (imul_py (-4477122819/5000000000) (-4464797579/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-165177647/5000000000) (165177647/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1279137963/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3775456989/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2321150233/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1074904983/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1956574797/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1258485137/10000000000) := imul_px (-1956574797/10000000000) (-1258485137/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1775220569/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-716603023/2500000000) := imul_px (-1775220569/5000000000) (-716603023/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (35979599/62500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7082676939/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1739950183/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-3703213489/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2535301337426387689/120000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3069325030239462959/144000000000000000) := imul_nn (2535301337426387689/120000000000000000) (3069325030239462959/144000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1194303/524288) (1292481/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (4857/2048) (49089/524288) (by norm_num) hx4
  have hc4r : (-391541509/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6495767657/10000000000) := cos_encl2 _ (4857/2048) (isub (-391541509/500000000) (-6495767657/10000000000) (imul_py (-28716131/40000000) (-7147565087/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-65179743/1000000000) (65179743/1000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (6258743133/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (954200039/1250000000) := sin_encl2 _ (4857/2048) (iadd (6258743133/10000000000) (954200039/1250000000) (imul_nn (17327287/25000000) (1392285729/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-672171667/10000000000) (672171667/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-391541509/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6495767657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (6258743133/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (954200039/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-582030267/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1623941139/10000000000) := imul_px (-582030267/2500000000) (-1623941139/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1564685037/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (567371061/2500000000) := imul_nn (1564685037/10000000000) (567371061/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (857153693/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (27293679/50000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3567532939/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2568471367/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5886787404376380497/240000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (7126752020053379219/288000000000000000) := imul_nn (5886787404376380497/240000000000000000) (7126752020053379219/288000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1488643/262144) (1545725/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (11853/2048) (28541/262144) (by norm_num) hx5
  have hc5r : (8227000691/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2328662247/2500000000) := cos_encl2 _ (11853/2048) (isub (8227000691/10000000000) (2328662247/2500000000) (imul_nn (8744755627/10000000000) (2199223513/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-64719367/1250000000) (64719367/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2856625547/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3769537223/10000000000) := sin_encl2 _ (11853/2048) (iadd (-2856625547/5000000000) (-3769537223/10000000000) (imul_py (-4755486837/10000000000) (-118182537/250000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-957764257/10000000000) (957764257/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (8227000691/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2328662247/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2856625547/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3769537223/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1645399059/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2278074977/10000000000) := imul_nn (1645399059/10000000000) (2278074977/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-349321117/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-15078139/200000000) := imul_px (-349321117/2500000000) (-15078139/200000000) hp5 hs5 (by norm_num)
  have hS5 : (5074013831/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7736810777/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-4266175173/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1472712421/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-241775337/2500000000) (0) hM hS5 (by norm_num)
  have e2 := imul_px (-16398481149/1250000000) (-89778185531/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (1645399059/2000000000) (2278074977/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (-24785591049/2000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (-39193905323/5000000000) := iadd (-24785591049/2000000000) (-39193905323/5000000000) (iadd (-6607747527/500000000) (-89778185531/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9666172529/1250000000) (11895615209/1000000000) hT hS5 (by norm_num)
  have f2 := imul_nx (0) (533271897/5000000000) hM hI5 (by norm_num)
  have f3 := icmul (-349321117/500000000) (-15078139/40000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (20008092797/2500000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (12594257443/1000000000) := isub (20008092797/2500000000) (12594257443/1000000000) (isub (38131418219/5000000000) (11895615209/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-284759373/10000000000) (0) hM hr5 (by norm_num)
  have u2 := imul_px (-2685466733/1250000000) (-1436218917/1250000000) hT hi5 (by norm_num)
  have hY := iadd (-21768493237/10000000000) (-1436218917/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (12538169357/5000000000) (3502619377/1000000000) hT hr5 (by norm_num)
  have v2 := imul_nx (0) (174660559/10000000000) hM hi5 (by norm_num)
  have hYI := isub (4980335631/2000000000) (3502619377/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2365263022039/10000000000) (-1161330333719/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (114302083333/10000000000) (153753472223/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-269412325227/5000000000) (-382170367657/10000000000) hw hr5 (by norm_num)
  have g2 := imul_px (-2685466733/1250000000) (-4308656751/5000000000) hwi hi5 (by norm_num)
  have hZ := iadd (-280154192159/5000000000) (-390787681159/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3761450807/2000000000) (3502619377/1000000000) hwi hr5 (by norm_num)
  have g4 := imul_nx (175107001967/10000000000) (330494528343/10000000000) hw hi5 (by norm_num)
  have hZI := isub (-77921818577/2500000000) (-140080808197/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-127521552649/10000000000) ≤ PRe2 5 σ t ∧ PRe2 5 σ t ≤ (-37008346023/5000000000) := PRe2_encl 5 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (57324486397/10000000000) ≤ PIm2 5 σ t ∧ PIm2 5 σ t ≤ (111157055217/10000000000) := PIm2_encl 5 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (37008346023/5000000000)^2 ≤ PRe2 5 σ t ^ 2 := sq_lo_neg (d := (37008346023/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (57324486397/10000000000)^2 ≤ PIm2 5 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 5 σ t (7/8) (1) (44281/2880) (1025797/4194304) (37008346023/5000000000) (57324486397/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (44281/2880) ≤ t) (h4 : t ≤ (1489/96)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (44281/2880) ≤ t ∧ t ≤ (1489/96) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2r : (1705180572351872163/160000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (516048075927540913/48000000000000000) := imul_nn (1705180572351872163/160000000000000000) (516048075927540913/48000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4586449/1048576) (4684847/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4527/1024) (49199/1048576) (by norm_num) hx2
  have hc2r : (-3323207951/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-484246593/2000000000) := cos_encl2 _ (4527/1024) (isub (-3323207951/10000000000) (-484246593/2000000000) (imul_py (-1436901053/5000000000) (-287063881/1000000000) pt12.1 hd2.1 (by norm_num)) (imul_nx (-89881169/2000000000) (89881169/2000000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-4856502079/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9432784563/10000000000) := sin_encl2 _ (4527/1024) (iadd (-4856502079/5000000000) (-9432784563/10000000000) (imul_py (-598635367/625000000) (-9567622849/10000000000) pt12.2 hd2.1 (by norm_num)) (imul_nx (-67419143/5000000000) (67419143/5000000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3323207951/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-484246593/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-4856502079/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9432784563/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-987995901/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1210616193/10000000000) := imul_px (-987995901/5000000000) (-1210616193/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-5775388379/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4716391157/10000000000) := imul_px (-5775388379/10000000000) (-4716391157/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4012004099/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8789383807/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5775388379/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4716391157/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3r : (24323825377235654509/1440000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1635833697828139511/96000000000000000) := imul_nn (24323825377235654509/1440000000000000000) (1635833697828139511/96000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (4535273/1048576) (4690967/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4505/1024) (77847/1048576) (by norm_num) hx3
  have hc3r : (-118288939/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2364076917/10000000000) := cos_encl2 _ (4505/1024) (isub (-118288939/312500000) (-2364076917/10000000000) (imul_py (-1539451983/5000000000) (-3070418999/10000000000) pt15.1 hd3.1 (by norm_num)) (imul_nx (-353171041/5000000000) (353171041/5000000000) pt15.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1948559653/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1157427341/1250000000) := sin_encl2 _ (4505/1024) (iadd (-1948559653/2000000000) (-1157427341/1250000000) (imul_py (-9514218327/10000000000) (-4743999333/5000000000) pt15.2 hd3.1 (by norm_num)) (imul_nx (-114289969/5000000000) (114289969/5000000000) pt15.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-118288939/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2364076917/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1948559653/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1157427341/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-332111051/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-78802531/1000000000) := imul_px (-332111051/2000000000) (-78802531/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (-854816551/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-3086471621/10000000000) := imul_px (-854816551/2000000000) (-3086471621/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (6363452943/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8001358497/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-5024735567/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-3901431389/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4r : (10231083434118096533/480000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (103209615185442071/4800000000000000) := imul_nn (10231083434118096533/480000000000000000) (103209615185442071/4800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (2584463/1048576) (2781297/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (655/256) (98417/1048576) (by norm_num) hx4
  have hc4r : (-88648693/100000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3897334243/5000000000) := cos_encl2 _ (655/256) (isub (-88648693/100000000) (-3897334243/5000000000) (imul_py (-8348154201/10000000000) (-1662276717/2000000000) pt18.1 hd4.1 (by norm_num)) (imul_px (-516715099/10000000000) (516715099/10000000000) pt18.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (939502287/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6288838493/10000000000) := sin_encl2 _ (655/256) (iadd (939502287/2000000000) (6288838493/10000000000) (imul_nn (1370262633/2500000000) (1376324849/2500000000) pt18.2 hd4.1 (by norm_num)) (imul_nx (-783539097/10000000000) (783539097/10000000000) pt18.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-88648693/100000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3897334243/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (939502287/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (6288838493/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1567102933/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-121791637/625000000) := imul_px (-1567102933/5000000000) (-121791637/625000000) hp4 hc4 (by norm_num)
  have hi4 : (587188649/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (138965067/625000000) := imul_nn (587188649/5000000000) (138965067/625000000) hp4 hs4 (by norm_num)
  have hS4 : (3229247077/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1210538461/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2218773459/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2789710853/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp22 rp23 h1 h2
  have hx5r : (23755840066817689309/960000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (239645305161570011/9600000000000000) := imul_nn (23755840066817689309/960000000000000000) (239645305161570011/9600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3091259/524288) (3205317/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6149/1024) (57029/524288) (by norm_num) hx5
  have hc5r : (9259520189/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4957030161/5000000000) := cos_encl2 _ (6149/1024) (isub (9259520189/10000000000) (4957030161/5000000000) (imul_nn (1194793603/1250000000) (9615231687/10000000000) pt21.1 hd5.1 (by norm_num)) (imul_nx (-59765727/2000000000) (59765727/2000000000) pt21.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1896563769/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-168509713/1000000000) := sin_encl2 _ (6149/1024) (iadd (-1896563769/5000000000) (-168509713/1000000000) (imul_py (-549447709/2000000000) (-2730986123/10000000000) pt21.2 hd5.1 (by norm_num)) (imul_px (-1045888993/10000000000) (1045888993/10000000000) pt21.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (9259520189/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4957030161/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1896563769/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-168509713/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1851902823/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1482498423/5000000000) := imul_nn (1851902823/10000000000) (1482498423/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-283602551/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-67403841/2000000000) := imul_px (-283602551/2500000000) (-67403841/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (50811499/100000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9017689151/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-250237601/250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5916440911/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp25 rp26 h1 h2
  have hx6r : (79340901056846145001/2880000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (533585969936379821/19200000000000000) := imul_nn (79340901056846145001/2880000000000000000) (533585969936379821/19200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (2533379/1048576) (2787325/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1299/512) (126973/1048576) (by norm_num) hx6
  have hc6r : (-1783232623/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3739715589/5000000000) := cos_encl2 _ (1299/512) (isub (-1783232623/2000000000) (-3739715589/5000000000) (imul_py (-4113979397/5000000000) (-8167635499/10000000000) pt24.1 hd6.1 (by norm_num)) (imul_px (-688204321/10000000000) (688204321/10000000000) pt24.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (4645371477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1335940161/2000000000) := sin_encl2 _ (1299/512) (iadd (4645371477/10000000000) (1335940161/2000000000) (imul_nn (2820851161/5000000000) (142084249/250000000) pt24.2 hd6.1 (by norm_num)) (imul_nx (-199266169/2000000000) (199266169/2000000000) pt24.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1783232623/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3739715589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (4645371477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1335940161/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-232575947/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-623285337/5000000000) := imul_px (-232575947/1000000000) (-623285337/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (774227841/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (871191857/5000000000) := imul_nn (774227841/10000000000) (871191857/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (275539043/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7771118477/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-9235276199/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-4174057197/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-97138981/500000000) (0) hM hS6 (by norm_num)
  have e2 := imul_px (-143242981879/10000000000) (-64177578729/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-697727841/500000000) (-1869856011/2500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (-159140318319/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (-71657002773/10000000000) := iadd (-159140318319/10000000000) (-71657002773/10000000000) (iadd (-145185761499/10000000000) (-64177578729/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (21182542297/5000000000) (24106657109/2000000000) hT hS6 (by norm_num)
  have f2 := imul_nx (0) (46176381/200000000) hM hI6 (by norm_num)
  have f3 := icmul (2322683523/5000000000) (2613575571/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (1480098163/500000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (115887918499/10000000000) := isub (1480098163/500000000) (115887918499/10000000000) (isub (5007033193/1250000000) (24106657109/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (145359967/2500000000) hM hr6 (by norm_num)
  have u2 := imul_nn (2976005471/2500000000) (13512548699/5000000000) hT hi6 (by norm_num)
  have hY := iadd (2976005471/2500000000) (13803268633/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-36073498447/10000000000) (-19166456949/10000000000) hT hr6 (by norm_num)
  have v2 := imul_py (-435595929/10000000000) (0) hM hi6 (by norm_num)
  have hYI := isub (-36073498447/10000000000) (-936543051/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2408230251737/10000000000) (-1182006511019/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (76876736111/10000000000) (155104166667/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (147345465311/5000000000) (17503013481/312500000) hw hr6 (by norm_num)
  have g2 := imul_nn (2976005471/5000000000) (13512548699/5000000000) hwi hi6 (by norm_num)
  have hZ := iadd (75160735391/2500000000) (58712152879/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-36073498447/10000000000) (-4791614237/5000000000) hwi hr6 (by norm_num)
  have g4 := imul_py (-419606117019/10000000000) (-91514234907/5000000000) hw hi6 (by norm_num)
  have hZI := isub (146954971367/10000000000) (82004577709/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-84383995271/5000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (-69454548037/10000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (20504217519/5000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (8726214379/625000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (69454548037/10000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_neg (d := (69454548037/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (20504217519/5000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (3/4) (1) (1489/96) (547037/2097152) (69454548037/10000000000) (20504217519/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1489/96) ≤ t) (h4 : t ≤ (45059/2880)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1489/96) ≤ t ∧ t ≤ (45059/2880) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2r : (172016025308728641/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (15616259404445309603/1440000000000000000) := imul_nn (172016025308728641/16000000000000000) (15616259404445309603/1440000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1171211/262144) (1195765/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (4623/1024) (12277/262144) (by norm_num) hx2
  have hc2r : (-2423748083/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1503185609/10000000000) := cos_encl2 _ (4623/1024) (isub (-2423748083/10000000000) (-1503185609/10000000000) (imul_py (-245568009/1250000000) (-98119481/500000000) pt27.1 hd2.1 (by norm_num)) (imul_nx (-459204011/10000000000) (459204011/10000000000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-395885407/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4851185539/5000000000) := sin_encl2 _ (4623/1024) (iadd (-395885407/400000000) (-4851185539/5000000000) (imul_py (-9805129607/10000000000) (-4897188323/5000000000) pt27.2 hd2.1 (by norm_num)) (imul_nx (-1437587/156250000) (1437587/156250000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2423748083/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1503185609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-395885407/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4851185539/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-171384911/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-974695039/10000000000) := imul_px (-171384911/1000000000) (-974695039/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-6998333047/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-6291207753/10000000000) := imul_px (-6998333047/10000000000) (-6291207753/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (828615089/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (9025304961/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-6998333047/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-6291207753/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp31 rp32 h1 h2
  have hx3r : (817916848912714021/48000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (49502371115136425941/2880000000000000000) := imul_nn (817916848912714021/48000000000000000) (49502371115136425941/2880000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2345435/524288) (2423333/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4657/1024) (38949/524288) (by norm_num) hx3
  have hc3r : (-474164003/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-112572549/1250000000) := cos_encl2 _ (4657/1024) (isub (-474164003/2000000000) (-112572549/1250000000) (imul_py (-81898007/500000000) (-1633440267/10000000000) pt30.1 hd3.1 (by norm_num)) (imul_nx (-5862879/80000000) (5862879/80000000) pt30.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9986625249/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4858018759/5000000000) := sin_encl2 _ (4657/1024) (iadd (-9986625249/10000000000) (-4858018759/5000000000) (imul_py (-98649423/100000000) (-9837720467/10000000000) pt30.2 hd3.1 (by norm_num)) (imul_nx (-121682949/10000000000) (121682949/10000000000) pt30.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-474164003/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-112572549/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9986625249/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4858018759/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-684396987/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-453233027/10000000000) := imul_px (-684396987/5000000000) (-453233027/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5765782459/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4889767907/10000000000) := imul_px (-5765782459/10000000000) (-4889767907/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1729339229/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4286035967/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-6382057753/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-559048783/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp34 rp35 h1 h2
  have hx4r : (344032050617688077/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3123251880887061301/144000000000000000) := imul_nn (344032050617688077/16000000000000000) (3123251880887061301/144000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1390645/524288) (1488843/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (703/256) (49099/524288) (by norm_num) hx4
  have hc4r : (-4794422273/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4413389639/5000000000) := cos_encl2 _ (703/256) (isub (-4794422273/5000000000) (-4413389639/5000000000) (imul_py (-4614022337/5000000000) (-183751583/200000000) pt33.1 hd4.1 (by norm_num)) (imul_px (-2818749/78125000) (2818749/78125000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2971595683/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2358441301/5000000000) := sin_encl2 _ (703/256) (iadd (2971595683/10000000000) (2358441301/5000000000) (imul_nn (3835792013/10000000000) (60198223/156250000) pt33.2 hd4.1 (by norm_num)) (imul_nx (-86419633/1000000000) (86419633/1000000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4794422273/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4413389639/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2971595683/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2358441301/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-4794423417/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-742240453/2000000000) := imul_px (-4794423417/10000000000) (-742240453/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (624700827/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (294805233/1250000000) := imul_nn (624700827/5000000000) (294805233/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (2122933499/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4860869669/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2878678463/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2205633449/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp37 rp38 h1 h2
  have hx5r : (798817683870995221/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (7251966289640821441/288000000000000000) := imul_nn (798817683870995221/32000000000000000) (7251966289640821441/288000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (400651/65536) (414901/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (12743/2048) (7125/65536) (by norm_num) hx5
  have hc5r : (4928052503/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2009537281/2000000000) := cos_encl2 _ (12743/2048) (isub (4928052503/5000000000) (2009537281/2000000000) (imul_nn (9922401213/10000000000) (4990695099/5000000000) pt36.1 hd5.1 (by norm_num)) (imul_nx (-66296207/10000000000) (66296207/10000000000) pt36.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-423740079/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5987181/125000000) := sin_encl2 _ (12743/2048) (iadd (-423740079/2500000000) (5987181/125000000) (imul_py (-609794831/10000000000) (-121238201/2000000000) pt36.2 hd5.1 (by norm_num)) (imul_px (-217033097/2000000000) (217033097/2000000000) pt36.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (4928052503/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2009537281/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-423740079/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (5987181/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (3604532169/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (4493463707/10000000000) := imul_nn (3604532169/10000000000) (4493463707/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-94751199/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (214203983/10000000000) := imul_px (-94751199/1250000000) (214203983/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1431866417/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (146161459/156250000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-3068180861/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-8608329813/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp40 rp41 h1 h2
  have hx6r : (2667929849679183169/96000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (16146977984797406551/576000000000000000) := imul_nn (2667929849679183169/96000000000000000) (16146977984797406551/576000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (696829/262144) (760323/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (1423/512) (31747/262144) (by norm_num) hx6
  have hc6r : (-9780079493/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8853060777/10000000000) := cos_encl2 _ (1423/512) (isub (-9780079493/10000000000) (-8853060777/10000000000) (imul_py (-584428509/625000000) (-4641142063/5000000000) pt39.1 hd6.1 (by norm_num)) (imul_px (-429223349/10000000000) (429223349/10000000000) pt39.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (2385791311/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4676656399/10000000000) := sin_encl2 _ (1423/512) (iadd (2385791311/10000000000) (4676656399/10000000000) (imul_nn (43977857/125000000) (70884383/200000000) pt39.2 hd6.1 (by norm_num)) (imul_nx (-1132437249/10000000000) (1132437249/10000000000) pt39.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-9780079493/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8853060777/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (2385791311/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4676656399/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-798540409/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-361125971/1250000000) := imul_px (-798540409/2000000000) (-361125971/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (194638041/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1909237607/10000000000) := imul_nn (194638041/2500000000) (1909237607/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1734763623/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (808165701/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-143677141/125000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3349546103/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7r : (2897460211941970331/96000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (7306730450526958003/240000000000000000) := imul_nn (2897460211941970331/96000000000000000) (7306730450526958003/240000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (5294399/1048576) (5570241/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (5305/1024) (137921/1048576) (by norm_num) hx7
  have hc7r : (3300713553/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2843599069/5000000000) := cos_encl2 _ (5305/1024) (isub (3300713553/10000000000) (2843599069/5000000000) (imul_nn (4474434387/10000000000) (564184663/1250000000) pt42.1 hd7.1 (by norm_num)) (imul_nx (-586860417/5000000000) (586860417/5000000000) pt42.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1903429389/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-103157817/125000000) := sin_encl2 _ (5305/1024) (iadd (-1903429389/2000000000) (-103157817/125000000) (imul_py (-2230870383/2500000000) (-8846290773/10000000000) pt42.2 hd7.1 (by norm_num)) (imul_px (-593665413/10000000000) (593665413/10000000000) pt42.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3300713553/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2843599069/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1903429389/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-103157817/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (978185749/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (107477983/500000000) := imul_nn (978185749/10000000000) (107477983/500000000) hp7 hc7 (by norm_num)
  have hi7 : (-3597144789/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1956571/8000000) := imul_px (-3597144789/10000000000) (-1956571/8000000) hp7 hs7 (by norm_num)
  have hS7 : (678237343/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2153721317/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-15091316069/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-2286201489/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp46 rp47 h1 h2
  have hx8r : (3096288455559883589/96000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (93697556426591877893/2880000000000000000) := imul_nn (3096288455559883589/96000000000000000) (93697556426591877893/2880000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 5 (109717/131072) (146539/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (1001/1024) (18411/131072) (by norm_num) hx8
  have hc8r : (437086657/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6755273911/10000000000) := cos_encl2 _ (1001/1024) (isub (437086657/1000000000) (6755273911/10000000000) (imul_nn (5535493879/10000000000) (2795323301/5000000000) pt45.1 hd8.1 (by norm_num)) (imul_px (-1164627309/10000000000) (1164627309/10000000000) pt45.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (7424157071/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1815305911/2000000000) := sin_encl2 _ (1001/1024) (iadd (7424157071/10000000000) (1815305911/2000000000) (imul_nn (513090377/625000000) (4145620297/5000000000) pt45.2 hd8.1 (by norm_num)) (imul_px (-785288961/10000000000) (785288961/10000000000) pt45.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (437086657/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (6755273911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (7424157071/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1815305911/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (59580759/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1194175481/5000000000) := imul_nn (59580759/500000000) (1194175481/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (202402387/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3209039097/10000000000) := imul_nn (202402387/1000000000) (3209039097/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (488070569/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1100323623/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-13067292199/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-5935766859/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp49 rp50 h1 h2
  have hx9r : (817916848913059469/24000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (99004742230232884549/2880000000000000000) := imul_nn (817916848913059469/24000000000000000) (99004742230232884549/2880000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (1396671/524288) (1552449/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (45/16) (77889/524288) (by norm_num) hx9
  have hc9r : (-4971743707/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2219700363/2500000000) := cos_encl2 _ (45/16) (isub (-4971743707/5000000000) (-2219700363/2500000000) (imul_py (-4731679867/5000000000) (-2339732283/2500000000) pt48.1 hd9.1 (by norm_num)) (imul_px (-1500399/31250000) (1500399/31250000) pt48.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (447572531/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (144929243/312500000) := sin_encl2 _ (45/16) (iadd (447572531/2500000000) (144929243/312500000) (imul_nn (319618083/1000000000) (323184507/1000000000) pt48.2 hd9.1 (by norm_num)) (imul_nx (-702945353/5000000000) (702945353/5000000000) pt48.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-4971743707/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2219700363/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (447572531/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (144929243/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1657248693/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-224880893/1000000000) := imul_px (-1657248693/5000000000) (-224880893/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (453441879/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1545912663/10000000000) := imul_nn (453441879/10000000000) (1545912663/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (295033583/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (87544273/100000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-157673129/125000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1097463549/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-87544273/200000000) (-221275187/10000000000) hM hS9 (by norm_num)
  have e2 := imul_px (-19734981999/1000000000) (-13617693537/2000000000) hT hI9 (by norm_num)
  have e3 := icmul (-14915238237/5000000000) (-2023928037/1000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-115778755057/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (-44274511621/5000000000) := iadd (-115778755057/5000000000) (-44274511621/5000000000) (iadd (-5043175841/250000000) (-8538717859/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1830437521/2000000000) (136967270733/10000000000) hT hS9 (by norm_num)
  have f2 := imul_nx (1646195323/10000000000) (157673129/250000000) hM hI9 (by norm_num)
  have f3 := icmul (4080976911/10000000000) (13913213967/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (-5533975761/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (131240098499/10000000000) := isub (-5533975761/5000000000) (131240098499/10000000000) (isub (569052489/2000000000) (13532107541/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (210825837/2500000000) (1657248693/10000000000) hM hr9 (by norm_num)
  have u2 := imul_nn (7033072477/10000000000) (12093277549/5000000000) hT hi9 (by norm_num)
  have hY := iadd (315055033/400000000) (25843803791/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-25928461409/5000000000) (-8719990877/2500000000) hT hr9 (by norm_num)
  have v2 := imul_py (-193239083/2500000000) (-1328443/78125000) hM hi9 (by norm_num)
  have hYI := isub (-25843441057/5000000000) (-4263375897/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-245093735653/1000000000) (-300950656467/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (19556857639/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (541424419001/10000000000) (812362546147/10000000000) hw hr9 (by norm_num)
  have g2 := imul_nn (0) (241865551/400000000) hwi hi9 (by norm_num)
  have hZ := iadd (541424419001/10000000000) (409204592461/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2592846141/2000000000) (0) hwi hr9 (by norm_num)
  have g4 := imul_py (-5920211087/156250000) (-109170904923/10000000000) hw hi9 (by norm_num)
  have hZI := isub (48103337109/5000000000) (5920211087/156250000) g3 g4 (by norm_num)
  have hPR2 : (-119733111473/5000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (-8490934833/1000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1375270921/2000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (160591812793/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8490934833/1000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_neg (d := (8490934833/1000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (1375270921/2000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (1/2) (5/8) (45059/2880) (699051/2097152) (8490934833/1000000000) (1375270921/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1489/96) ≤ t) (h4 : t ≤ (45059/2880)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1489/96) ≤ t ∧ t ≤ (45059/2880) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp51 rp52 h1 h2
  have hx2r : (172016025308728641/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (15616259404445309603/1440000000000000000) := imul_nn (172016025308728641/16000000000000000) (15616259404445309603/1440000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1171211/262144) (1195765/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (4623/1024) (12277/262144) (by norm_num) hx2
  have hc2r : (-2423748083/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1503185609/10000000000) := cos_encl2 _ (4623/1024) (isub (-2423748083/10000000000) (-1503185609/10000000000) (imul_py (-245568009/1250000000) (-98119481/500000000) pt27.1 hd2.1 (by norm_num)) (imul_nx (-459204011/10000000000) (459204011/10000000000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-395885407/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4851185539/5000000000) := sin_encl2 _ (4623/1024) (iadd (-395885407/400000000) (-4851185539/5000000000) (imul_py (-9805129607/10000000000) (-4897188323/5000000000) pt27.2 hd2.1 (by norm_num)) (imul_nx (-1437587/156250000) (1437587/156250000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2423748083/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1503185609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-395885407/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4851185539/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-157160653/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-446899651/5000000000) := imul_px (-157160653/1000000000) (-446899651/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-3208749783/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2884531509/5000000000) := imul_px (-3208749783/5000000000) (-2884531509/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (842839347/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4553100349/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-3208749783/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2884531509/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp53 rp54 h1 h2
  have hx3r : (817916848912714021/48000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (49502371115136425941/2880000000000000000) := imul_nn (817916848912714021/48000000000000000) (49502371115136425941/2880000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2345435/524288) (2423333/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4657/1024) (38949/524288) (by norm_num) hx3
  have hc3r : (-474164003/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-112572549/1250000000) := cos_encl2 _ (4657/1024) (isub (-474164003/2000000000) (-112572549/1250000000) (imul_py (-81898007/500000000) (-1633440267/10000000000) pt30.1 hd3.1 (by norm_num)) (imul_nx (-5862879/80000000) (5862879/80000000) pt30.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9986625249/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4858018759/5000000000) := sin_encl2 _ (4657/1024) (iadd (-9986625249/10000000000) (-4858018759/5000000000) (imul_py (-98649423/100000000) (-9837720467/10000000000) pt30.2 hd3.1 (by norm_num)) (imul_nx (-121682949/10000000000) (121682949/10000000000) pt30.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-474164003/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-112572549/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9986625249/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4858018759/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-37286183/312500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-395076691/10000000000) := imul_px (-37286183/312500000) (-395076691/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5025948951/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2131170073/5000000000) := imul_px (-5025948951/10000000000) (-2131170073/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (3617617807/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8711124007/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-11443448517/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-2507850791/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4r : (344032050617688077/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3123251880887061301/144000000000000000) := imul_nn (344032050617688077/16000000000000000) (3123251880887061301/144000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1390645/524288) (1488843/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (703/256) (49099/524288) (by norm_num) hx4
  have hc4r : (-4794422273/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4413389639/5000000000) := cos_encl2 _ (703/256) (isub (-4794422273/5000000000) (-4413389639/5000000000) (imul_py (-4614022337/5000000000) (-183751583/200000000) pt33.1 hd4.1 (by norm_num)) (imul_px (-2818749/78125000) (2818749/78125000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2971595683/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2358441301/5000000000) := sin_encl2 _ (703/256) (iadd (2971595683/10000000000) (2358441301/5000000000) (imul_nn (3835792013/10000000000) (60198223/156250000) pt33.2 hd4.1 (by norm_num)) (imul_nx (-86419633/1000000000) (86419633/1000000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4794422273/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4413389639/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2971595683/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2358441301/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-4031613991/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-3120736373/10000000000) := imul_px (-4031613991/10000000000) (-3120736373/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (262654317/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (30987587/156250000) := imul_nn (262654317/2500000000) (30987587/156250000) hp4 hs4 (by norm_num)
  have hS4 : (3203621623/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2795193817/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-10392831249/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2012049399/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5r : (798817683870995221/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (7251966289640821441/288000000000000000) := imul_nn (798817683870995221/32000000000000000) (7251966289640821441/288000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (400651/65536) (414901/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (12743/2048) (7125/65536) (by norm_num) hx5
  have hc5r : (4928052503/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2009537281/2000000000) := cos_encl2 _ (12743/2048) (isub (4928052503/5000000000) (2009537281/2000000000) (imul_nn (9922401213/10000000000) (4990695099/5000000000) pt36.1 hd5.1 (by norm_num)) (imul_nx (-66296207/10000000000) (66296207/10000000000) pt36.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-423740079/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5987181/125000000) := sin_encl2 _ (12743/2048) (iadd (-423740079/2500000000) (5987181/125000000) (imul_py (-609794831/10000000000) (-121238201/2000000000) pt36.2 hd5.1 (by norm_num)) (imul_px (-217033097/2000000000) (217033097/2000000000) pt36.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (4928052503/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2009537281/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-423740079/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (5987181/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1473830609/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1837299743/5000000000) := imul_nn (1473830609/5000000000) (1837299743/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-309937037/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (87584311/5000000000) := imul_px (-309937037/5000000000) (87584311/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (6151282841/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (115812339/125000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-11012705323/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3936514487/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp59 rp60 h1 h2
  have hx6r : (2667929849679183169/96000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (16146977984797406551/576000000000000000) := imul_nn (2667929849679183169/96000000000000000) (16146977984797406551/576000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (696829/262144) (760323/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (1423/512) (31747/262144) (by norm_num) hx6
  have hc6r : (-9780079493/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8853060777/10000000000) := cos_encl2 _ (1423/512) (isub (-9780079493/10000000000) (-8853060777/10000000000) (imul_py (-584428509/625000000) (-4641142063/5000000000) pt39.1 hd6.1 (by norm_num)) (imul_px (-429223349/10000000000) (429223349/10000000000) pt39.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (2385791311/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4676656399/10000000000) := sin_encl2 _ (1423/512) (iadd (2385791311/10000000000) (4676656399/10000000000) (imul_nn (43977857/125000000) (70884383/200000000) pt39.2 hd6.1 (by norm_num)) (imul_nx (-1132437249/10000000000) (1132437249/10000000000) pt39.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-9780079493/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8853060777/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (2385791311/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4676656399/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3191523491/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2309296739/10000000000) := imul_px (-3191523491/10000000000) (-2309296739/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (622327151/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1526128573/10000000000) := imul_nn (622327151/10000000000) (1526128573/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (59195187/200000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6955690381/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2597594543/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-6346900401/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-2608383893/10000000000) (-739939837/10000000000) hM hS6 (by norm_num)
  have e2 := imul_px (-8128125869/500000000) (-98443069761/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-9574570473/5000000000) (-6927890217/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (-184320042219/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (-7064924377/625000000) := iadd (-184320042219/10000000000) (-7064924377/625000000) (iadd (-165170901273/10000000000) (-49591504799/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (45907100751/10000000000) (435300629/40000000) hT hS6 (by norm_num)
  have f2 := imul_nx (15867251/100000000) (779278363/2000000000) hM hI6 (by norm_num)
  have f3 := icmul (1866981453/5000000000) (4578385719/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (16426968749/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (25876117311/2500000000) := isub (16426968749/5000000000) (25876117311/2500000000) (isub (5251338617/1250000000) (2144768643/200000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (72165523/1250000000) (119682131/1000000000) hM hr6 (by norm_num)
  have u2 := imul_nn (4826276707/5000000000) (23877023393/10000000000) hT hi6 (by norm_num)
  have hY := iadd (5114938799/5000000000) (25073844703/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-12483234113/2500000000) (-8954538657/2500000000) hT hr6 (by norm_num)
  have v2 := imul_py (-114459643/2000000000) (-155581787/10000000000) hM hi6 (by norm_num)
  have hYI := isub (-9955470933/2000000000) (-35245856413/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-245062485653/1000000000) (-300911593967/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (19388020833/5000000000) (19556857639/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (27795766507/500000000) (31284907189/400000000) hw hr6 (by norm_num)
  have g2 := imul_nn (2413138353/10000000000) (11938511697/10000000000) hwi hi6 (by norm_num)
  have hZ := iadd (558328468493/10000000000) (397030595711/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-24966468227/10000000000) (-8954538657/10000000000) hwi hr6 (by norm_num)
  have g4 := imul_py (-186998430763/5000000000) (-149812363981/10000000000) hw hi6 (by norm_num)
  have hZI := isub (62422947877/5000000000) (365042322869/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-189102402509/10000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (-26781275293/2500000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (26105418239/5000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (3336579471/250000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (26781275293/2500000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_neg (d := (26781275293/2500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (26105418239/5000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (5/8) (3/4) (45059/2880) (1368723/4194304) (26781275293/2500000000) (26105418239/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (45059/2880) ≤ t) (h4 : t ≤ (5681/360)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (45059/2880) ≤ t ∧ t ≤ (5681/360) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2r : (1735139933822700657/160000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1968884566383048977/180000000000000000) := imul_nn (1735139933822700657/160000000000000000) (1968884566383048977/180000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4783015/1048576) (4881497/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4719/1024) (49241/1048576) (by norm_num) hx2
  have hc2r : (-1505094111/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5698257/100000000) := cos_encl2 _ (4719/1024) (isub (-1505094111/10000000000) (-5698257/100000000) (imul_py (-1038032181/10000000000) (-103688763/1000000000) pt61.1 hd2.1 (by norm_num)) (imul_nx (-46706193/1000000000) (46706193/1000000000) pt61.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1249340551/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9886266093/10000000000) := sin_encl2 _ (4719/1024) (iadd (-1249340551/1250000000) (-9886266093/10000000000) (imul_py (-621623659/625000000) (-9935011957/10000000000) pt61.2 hd2.1 (by norm_num)) (imul_nx (-6093233/1250000000) (6093233/1250000000) pt61.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1505094111/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-5698257/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1249340551/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9886266093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-133032813/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-369486163/10000000000) := imul_px (-133032813/1250000000) (-369486163/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-110427173/156250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-6410448889/10000000000) := imul_px (-110427173/156250000) (-6410448889/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1116967187/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (9630513837/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-110427173/156250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-6410448889/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp31 rp32 h1 h2
  have hx3r : (24751185557527186751/1440000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6241216411928583319/360000000000000000) := imul_nn (24751185557527186751/1440000000000000000) (6241216411928583319/360000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (4846467/1048576) (5002365/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4809/1024) (77949/1048576) (by norm_num) hx3
  have hc3r : (-36171019/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (582735861/10000000000) := cos_encl2 _ (4809/1024) (isub (-36171019/400000000) (582735861/10000000000) (imul_py (-5031007/312500000) (-16054739/1000000000) pt62.1 hd3.1 (by norm_num)) (imul_nx (-743283251/10000000000) (743283251/10000000000) pt62.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-5005335913/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9959109077/10000000000) := sin_encl2 _ (4809/1024) (iadd (-5005335913/5000000000) (-9959109077/10000000000) (imul_py (-1249837999/1250000000) (-9971076911/10000000000) pt62.2 hd3.1 (by norm_num)) (imul_nx (-5983917/5000000000) (5983917/5000000000) pt62.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-36171019/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (582735861/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-5005335913/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9959109077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-261041921/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (67288561/2000000000) := imul_px (-261041921/5000000000) (67288561/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (-36122911/62500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-5012097973/10000000000) := imul_px (-36122911/62500000) (-5012097973/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4206826827/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4983478321/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-401468901/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-5711273431/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp34 rp35 h1 h2
  have hx4r : (10410839602943188087/480000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (393776913276357559/18000000000000000) := imul_nn (10410839602943188087/480000000000000000) (393776913276357559/18000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (744297/262144) (793495/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (6007/2048) (24599/262144) (by norm_num) hx4
  have hc4r : (-2494419249/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1193268993/1250000000) := cos_encl2 _ (6007/2048) (isub (-2494419249/2500000000) (-1193268993/1250000000) (imul_py (-611465723/625000000) (-2435094343/2500000000) pt63.1 hd4.1 (by norm_num)) (imul_px (-48556357/2500000000) (48556357/2500000000) pt63.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (571315507/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (597571557/2000000000) := sin_encl2 _ (6007/2048) (iadd (571315507/5000000000) (597571557/2000000000) (imul_nn (103034399/500000000) (2069800819/10000000000) pt63.2 hd4.1 (by norm_num)) (imul_nx (-459028483/5000000000) (459028483/5000000000) pt63.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2494419249/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1193268993/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (571315507/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (597571557/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-623604961/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-4013661111/10000000000) := imul_px (-623604961/1250000000) (-4013661111/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (240208499/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1493929249/10000000000) := imul_nn (240208499/5000000000) (1493929249/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1712406983/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5953295531/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-6183293917/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-9928617613/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp37 rp38 h1 h2
  have hx5r : (24173220965442023951/960000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (914321678054317819/36000000000000000) := imul_nn (24173220965442023951/960000000000000000) (914321678054317819/36000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (24857/524288) (138983/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5/32) (57063/524288) (by norm_num) hx5
  have hc5r : (2412574963/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (627971731/625000000) := cos_encl2 _ (5/32) (isub (2412574963/2500000000) (627971731/625000000) (imul_nn (9819669709/10000000000) (9878177839/10000000000) pt64.1 hd5.1 (by norm_num)) (imul_px (-169369857/10000000000) (169369857/10000000000) pt64.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (471801557/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (328910159/1250000000) := sin_encl2 _ (5/32) (iadd (471801557/10000000000) (328910159/1250000000) (imul_nn (1546932901/10000000000) (194518741/1250000000) pt64.2 hd5.1 (by norm_num)) (imul_px (-67195709/625000000) (67195709/625000000) pt64.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (2412574963/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (627971731/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (471801557/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (328910159/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (882316499/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2246700837/5000000000) := imul_nn (882316499/2500000000) (2246700837/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (43136307/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (235349043/2000000000) := imul_nn (43136307/2500000000) (235349043/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (3477039981/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2089339441/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-6097021303/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-4375936199/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp40 rp41 h1 h2
  have hx6r : (80734889923904845139/2880000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2035797108937927309/72000000000000000) := imul_nn (80734889923904845139/2880000000000000000) (2035797108937927309/72000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (3040627/1048576) (3294861/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6187/2048) (127117/1048576) (by norm_num) hx6
  have hc6r : (-10073213387/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-388343191/400000000) := cos_encl2 _ (6187/2048) (isub (-10073213387/10000000000) (-388343191/400000000) (imul_py (-4963685219/5000000000) (-2463605681/2500000000) pt65.1 hd6.1 (by norm_num)) (imul_px (-145842949/10000000000) (145842949/10000000000) pt65.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9273013/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2406521987/10000000000) := sin_encl2 _ (6187/2048) (iadd (-9273013/10000000000) (2406521987/10000000000) (imul_nn (4664861/39062500) (601522279/5000000000) pt65.2 hd6.1 (by norm_num)) (imul_nx (-1203477429/10000000000) (1203477429/10000000000) pt65.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-10073213387/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-388343191/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9273013/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2406521987/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-514046687/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1584094083/5000000000) := imul_px (-514046687/1250000000) (-1584094083/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3785693/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (98245881/1000000000) := imul_px (-3785693/10000000000) (98245881/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (1420853233/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7278509039/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-12197828299/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1942353397/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7r : (87680765406241263361/2880000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (921226296399024577/30000000000000000) := imul_nn (87680765406241263361/2880000000000000000) (921226296399024577/30000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2784971/524288) (2922805/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2787/512) (68917/524288) (by norm_num) hx7
  have hc7r : (2819788573/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7654595647/10000000000) := cos_encl2 _ (2787/512) (isub (2819788573/5000000000) (7654595647/10000000000) (imul_nn (6618248451/10000000000) (3337962171/5000000000) pt66.1 hd7.1 (by norm_num)) (imul_nx (-195734261/2000000000) (195734261/2000000000) pt66.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-8322811131/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-812925601/1250000000) := sin_encl2 _ (2787/512) (iadd (-8322811131/10000000000) (-812925601/1250000000) (imul_py (-7445269249/10000000000) (-738094669/1000000000) pt66.2 hd7.1 (by norm_num)) (imul_px (-438770941/5000000000) (438770941/5000000000) pt66.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2819788573/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (7654595647/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-8322811131/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-812925601/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (835660821/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2893166303/10000000000) := imul_nn (835660821/5000000000) (2893166303/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-196608007/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1927322017/10000000000) := imul_px (-196608007/625000000) (-1927322017/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1128257027/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5085837671/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-15343556411/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1939347121/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-5085837671/10000000000) (-84619277/500000000) hM hS7 (by norm_num)
  have e2 := imul_px (-60532461091/2500000000) (-151710142231/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (5849625747/5000000000) (20252164121/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (-235516430541/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (-2663007273/200000000) := iadd (-235516430541/10000000000) (-2663007273/200000000) (iadd (-49443136407/2000000000) (-153402527771/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (35304259291/5000000000) (40128671957/2500000000) hT hS7 (by norm_num)
  have f2 := imul_nx (3636275851/10000000000) (3835889103/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (-1376256049/625000000) (-13491254119/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (15285598899/2000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (178898508761/10000000000) := isub (15285598899/2000000000) (178898508761/10000000000) (isub (7867092547/1250000000) (156878411977/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-90411447/625000000) (-125349123/2000000000) hM hr7 (by norm_num)
  have u2 := imul_px (-9928267447/2000000000) (-3769236231/1250000000) hT hi7 (by norm_num)
  have hY := iadd (-51087920387/10000000000) (-30780635463/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (26148639537/10000000000) (5706971447/1250000000) hT hr7 (by norm_num)
  have v2 := imul_nx (180686439/2500000000) (196608007/1250000000) hM hi7 (by norm_num)
  have hYI := isub (24575775481/10000000000) (2246651291/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-124669216821/500000000) (-2449687356529/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (39451388889/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-45086097141/625000000) (-40942154951/1000000000) hw hr7 (by norm_num)
  have g2 := imul_px (-12410334309/10000000000) (0) hwi hi7 (by norm_num)
  have hZ := iadd (-146757577713/2000000000) (-40942154951/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (2282788579/2000000000) hwi hr7 (by norm_num)
  have g4 := imul_nx (4721336377/100000000) (78435092011/1000000000) hw hi7 (by norm_num)
  have hZI := isub (-78435092011/1000000000) (-92143938961/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-7151927591/312500000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (-112480469521/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (44623970631/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (644503451/40000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (112480469521/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_neg (d := (112480469521/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (44623970631/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (1/2) (5/8) (5681/360) (3170597/8388608) (112480469521/10000000000) (44623970631/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (45059/2880) ≤ t) (h4 : t ≤ (5681/360)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (45059/2880) ≤ t ∧ t ≤ (5681/360) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp51 rp52 h1 h2
  have hx2r : (1735139933822700657/160000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1968884566383048977/180000000000000000) := imul_nn (1735139933822700657/160000000000000000) (1968884566383048977/180000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4783015/1048576) (4881497/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4719/1024) (49241/1048576) (by norm_num) hx2
  have hc2r : (-1505094111/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5698257/100000000) := cos_encl2 _ (4719/1024) (isub (-1505094111/10000000000) (-5698257/100000000) (imul_py (-1038032181/10000000000) (-103688763/1000000000) pt61.1 hd2.1 (by norm_num)) (imul_nx (-46706193/1000000000) (46706193/1000000000) pt61.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1249340551/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9886266093/10000000000) := sin_encl2 _ (4719/1024) (iadd (-1249340551/1250000000) (-9886266093/10000000000) (imul_py (-621623659/625000000) (-9935011957/10000000000) pt61.2 hd2.1 (by norm_num)) (imul_nx (-6093233/1250000000) (6093233/1250000000) pt61.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1505094111/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-5698257/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1249340551/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9886266093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-487966499/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-338820309/10000000000) := imul_px (-487966499/5000000000) (-338820309/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-50631081/78125000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-5878407623/10000000000) := imul_px (-50631081/78125000) (-5878407623/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4512033501/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (9661179691/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-50631081/78125000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-5878407623/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp53 rp54 h1 h2
  have hx3r : (24751185557527186751/1440000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6241216411928583319/360000000000000000) := imul_nn (24751185557527186751/1440000000000000000) (6241216411928583319/360000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (4846467/1048576) (5002365/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4809/1024) (77949/1048576) (by norm_num) hx3
  have hc3r : (-36171019/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (582735861/10000000000) := cos_encl2 _ (4809/1024) (isub (-36171019/400000000) (582735861/10000000000) (imul_py (-5031007/312500000) (-16054739/1000000000) pt62.1 hd3.1 (by norm_num)) (imul_nx (-743283251/10000000000) (743283251/10000000000) pt62.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-5005335913/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9959109077/10000000000) := sin_encl2 _ (4809/1024) (iadd (-5005335913/5000000000) (-9959109077/10000000000) (imul_py (-1249837999/1250000000) (-9971076911/10000000000) pt62.2 hd3.1 (by norm_num)) (imul_nx (-5983917/5000000000) (5983917/5000000000) pt62.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-36171019/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (582735861/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-5005335913/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9959109077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-455092913/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (146636157/5000000000) := imul_px (-455092913/10000000000) (146636157/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-629756353/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-8737947/20000000) := imul_px (-629756353/1250000000) (-8737947/20000000) hp3 hs3 (by norm_num)
  have hS3 : (8568974089/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1990890401/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1439853649/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-10247381123/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4r : (10410839602943188087/480000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (393776913276357559/18000000000000000) := imul_nn (10410839602943188087/480000000000000000) (393776913276357559/18000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (744297/262144) (793495/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (6007/2048) (24599/262144) (by norm_num) hx4
  have hc4r : (-2494419249/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1193268993/1250000000) := cos_encl2 _ (6007/2048) (isub (-2494419249/2500000000) (-1193268993/1250000000) (imul_py (-611465723/625000000) (-2435094343/2500000000) pt63.1 hd4.1 (by norm_num)) (imul_px (-48556357/2500000000) (48556357/2500000000) pt63.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (571315507/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (597571557/2000000000) := sin_encl2 _ (6007/2048) (iadd (571315507/5000000000) (597571557/2000000000) (imul_nn (103034399/500000000) (2069800819/10000000000) pt63.2 hd4.1 (by norm_num)) (imul_nx (-459028483/5000000000) (459028483/5000000000) pt63.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2494419249/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1193268993/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (571315507/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (597571557/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-2097548979/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1687536453/5000000000) := imul_px (-2097548979/5000000000) (-1687536453/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (100995223/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (251247983/2000000000) := imul_nn (100995223/2500000000) (251247983/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (4373876131/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6579379099/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-111148483/100000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1123892651/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5r : (24173220965442023951/960000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (914321678054317819/36000000000000000) := imul_nn (24173220965442023951/960000000000000000) (914321678054317819/36000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (24857/524288) (138983/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5/32) (57063/524288) (by norm_num) hx5
  have hc5r : (2412574963/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (627971731/625000000) := cos_encl2 _ (5/32) (isub (2412574963/2500000000) (627971731/625000000) (imul_nn (9819669709/10000000000) (9878177839/10000000000) pt64.1 hd5.1 (by norm_num)) (imul_px (-169369857/10000000000) (169369857/10000000000) pt64.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (471801557/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (328910159/1250000000) := sin_encl2 _ (5/32) (iadd (471801557/10000000000) (328910159/1250000000) (imul_nn (1546932901/10000000000) (194518741/1250000000) pt64.2 hd5.1 (by norm_num)) (imul_px (-67195709/625000000) (67195709/625000000) pt64.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (2412574963/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (627971731/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (471801557/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (328910159/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (721527789/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1837274379/5000000000) := imul_nn (721527789/2500000000) (1837274379/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (28220299/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (962301611/10000000000) := imul_nn (28220299/2000000000) (962301611/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (7259987287/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (10253927857/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-2194749361/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-8028839597/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp59 rp60 h1 h2
  have hx6r : (80734889923904845139/2880000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2035797108937927309/72000000000000000) := imul_nn (80734889923904845139/2880000000000000000) (2035797108937927309/72000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (3040627/1048576) (3294861/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6187/2048) (127117/1048576) (by norm_num) hx6
  have hc6r : (-10073213387/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-388343191/400000000) := cos_encl2 _ (6187/2048) (isub (-10073213387/10000000000) (-388343191/400000000) (imul_py (-4963685219/5000000000) (-2463605681/2500000000) pt65.1 hd6.1 (by norm_num)) (imul_px (-145842949/10000000000) (145842949/10000000000) pt65.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9273013/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2406521987/10000000000) := sin_encl2 _ (6187/2048) (iadd (-9273013/10000000000) (2406521987/10000000000) (imul_nn (4664861/39062500) (601522279/5000000000) pt65.2 hd6.1 (by norm_num)) (imul_nx (-1203477429/10000000000) (1203477429/10000000000) pt65.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-10073213387/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-388343191/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9273013/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2406521987/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-164359079/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1266228267/5000000000) := imul_px (-164359079/500000000) (-1266228267/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3026053/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (785317897/10000000000) := imul_px (-3026053/10000000000) (785317897/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3972805707/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7721471323/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5488386429/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-72435217/100000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-2895551747/10000000000) (-496600713/5000000000) hM hS6 (by norm_num)
  have e2 := imul_px (-173219573907/10000000000) (-14166052269/1250000000) hT hI6 (by norm_num)
  have e3 := icmul (-493077237/250000000) (-3798684801/2500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (-97919107567/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (-64758179391/5000000000) := iadd (-97919107567/5000000000) (-64758179391/5000000000) (iadd (-88057562827/5000000000) (-57160809789/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (62156476511/10000000000) (7615569199/625000000) hT hS6 (by norm_num)
  have f2 := imul_nx (72435217/400000000) (2058144911/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (-9078159/5000000000) (2355953691/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (53328279307/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (120056383077/10000000000) := isub (53328279307/10000000000) (120056383077/10000000000) (isub (58040186689/10000000000) (120038226759/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (633114133/10000000000) (1232693093/10000000000) hM hr6 (by norm_num)
  have u2 := imul_px (-23876399/5000000000) (12392752703/10000000000) hT hi6 (by norm_num)
  have hY := iadd (117072267/2000000000) (3406361449/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10374710309/2000000000) (-39621513529/10000000000) hT hr6 (by norm_num)
  have v2 := imul_nx (-73623553/2500000000) (113477/1000000000) hM hi6 (by norm_num)
  have hYI := isub (-10374937263/2000000000) (-39327019317/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-124653591821/500000000) (-2449374856529/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (39113715277/10000000000) (39451388889/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (620293535963/10000000000) (81951798183/1000000000) hw hr6 (by norm_num)
  have g2 := imul_px (-23876399/10000000000) (193636761/312500000) hwi hi6 (by norm_num)
  have hZ := iadd (155067414891/2500000000) (412857179091/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-25936775773/10000000000) (-4952689191/5000000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (-39157078633/2000000000) (754416751/10000000000) hw hi6 (by norm_num)
  have hZI := isub (-6672798131/2500000000) (185880014783/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-3880721633/200000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (-59170392237/5000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (72621077957/10000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (148575393107/10000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (59170392237/5000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_neg (d := (59170392237/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (72621077957/10000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (5/8) (3/4) (5681/360) (1368723/4194304) (59170392237/5000000000) (72621077957/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (1489/96) ≤ t) (h4 : t ≤ (5681/360)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1489/96) ≤ t ∧ t ≤ (5681/360) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2r : (172016025308728641/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1968884566383048977/180000000000000000) := imul_nn (172016025308728641/16000000000000000) (1968884566383048977/180000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1171211/262144) (1220341/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (4671/1024) (24565/262144) (by norm_num) hx2
  have hc2r : (-2429375429/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-142475943/2500000000) := cos_encl2 _ (4671/1024) (isub (-2429375429/10000000000) (-142475943/2500000000) (imul_py (-751469501/5000000000) (-1496340199/10000000000) pt67.1 hd2.1 (by norm_num)) (imul_nx (-926436427/10000000000) (926436427/10000000000) pt67.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-10027251091/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9702168887/10000000000) := sin_encl2 _ (4671/1024) (iadd (-10027251091/10000000000) (-9702168887/10000000000) (imul_py (-79091309/80000000) (-9843006353/10000000000) pt67.2 hd2.1 (by norm_num)) (imul_nx (-70418733/5000000000) (70418733/5000000000) pt67.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2429375429/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-142475943/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-10027251091/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9702168887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1444515661/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-142475909/5000000000) := imul_px (-1444515661/10000000000) (-142475909/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-2981120387/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2425541643/5000000000) := imul_px (-2981120387/5000000000) (-2425541643/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (8555484339/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4857524091/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-2981120387/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2425541643/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3r : (817916848912714021/48000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6241216411928583319/360000000000000000) := imul_nn (817916848912714021/48000000000000000) (6241216411928583319/360000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2345435/524288) (2501157/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4733/1024) (77861/524288) (by norm_num) hx3
  have hc3r : (-119049341/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (293507281/5000000000) := cos_encl2 _ (4733/1024) (isub (-119049341/500000000) (293507281/5000000000) (imul_py (-225489807/2500000000) (-89201303/1000000000) pt68.1 hd3.1 (by norm_num)) (imul_nx (-184878449/1250000000) (184878449/1250000000) pt68.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-10093188637/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-75902097/78125000) := sin_encl2 _ (4733/1024) (iadd (-10093188637/10000000000) (-75902097/78125000) (imul_py (-9959240411/10000000000) (-4924708321/5000000000) pt68.2 hd3.1 (by norm_num)) (imul_nx (-66974113/5000000000) (66974113/5000000000) pt68.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-119049341/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (293507281/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-10093188637/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-75902097/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1044518673/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (257518297/10000000000) := imul_px (-1044518673/10000000000) (257518297/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-69184313/156250000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-80962203/250000000) := imul_px (-69184313/156250000) (-80962203/250000000) hp3 hs3 (by norm_num)
  have hS3 : (3755482833/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9972566479/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-5195018403/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-4044785703/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4r : (344032050617688077/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (393776913276357559/18000000000000000) := imul_nn (344032050617688077/16000000000000000) (393776913276357559/18000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1390645/524288) (1587147/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (727/256) (98251/524288) (by norm_num) hx4
  have hc4r : (-5052556883/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8823591869/10000000000) := cos_encl2 _ (727/256) (isub (-5052556883/5000000000) (-8823591869/10000000000) (imul_py (-9548181921/10000000000) (-4690261857/5000000000) pt69.1 hd4.1 (by norm_num)) (imul_px (-111386369/2000000000) (111386369/2000000000) pt69.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1130402351/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4761224343/10000000000) := sin_encl2 _ (727/256) (iadd (1130402351/10000000000) (4761224343/10000000000) (imul_nn (2919721241/10000000000) (2971905453/10000000000) pt69.2 hd4.1 (by norm_num)) (imul_nx (-178931889/1000000000) (178931889/1000000000) pt69.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-5052556883/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8823591869/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1130402351/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4761224343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-3572698679/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-441179383/2000000000) := imul_px (-3572698679/10000000000) (-441179383/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (70650113/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1683347691/10000000000) := imul_nn (70650113/2500000000) (1683347691/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3938266987/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1941667391/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5053718177/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1281244743/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp22 rp23 h1 h2
  have hx5r : (798817683870995221/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (914321678054317819/36000000000000000) := imul_nn (798817683870995221/32000000000000000) (914321678054317819/36000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (6410463/1048576) (6866721/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6483/1024) (228129/1048576) (by norm_num) hx5
  have hc5r : (241201181/250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5046325011/5000000000) := cos_encl2 _ (6483/1024) (isub (241201181/250000000) (5046325011/5000000000) (imul_nn (4876076231/5000000000) (12485681/12500000) pt70.1 hd5.1 (by norm_num)) (imul_px (-52052611/5000000000) (52052611/5000000000) pt70.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-852964541/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (530325297/2000000000) := sin_encl2 _ (6483/1024) (iadd (-852964541/5000000000) (530325297/2000000000) (imul_nn (233593199/5000000000) (95702201/2000000000) pt70.2 hd5.1 (by norm_num)) (imul_px (-54327887/250000000) (54327887/250000000) pt70.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (241201181/250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (5046325011/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-852964541/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (530325297/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (964804091/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1509203823/5000000000) := imul_nn (964804091/5000000000) (1509203823/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-510192009/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (793021619/10000000000) := imul_px (-510192009/10000000000) (793021619/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (5867875169/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1078507721/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-10617628363/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-350825131/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp25 rp26 h1 h2
  have hx6r : (2667929849679183169/96000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2035797108937927309/72000000000000000) := imul_nn (2667929849679183169/96000000000000000) (2035797108937927309/72000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (696829/262144) (823811/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (1485/512) (63491/262144) (by norm_num) hx6
  have hc6r : (-10289056171/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8847163771/10000000000) := cos_encl2 _ (1485/512) (isub (-10289056171/10000000000) (-8847163771/10000000000) (imul_py (-9710515479/10000000000) (-9425704463/10000000000) pt71.1 hd6.1 (by norm_num)) (imul_px (-144635173/2500000000) (144635173/2500000000) pt71.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-6647453/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4740576901/10000000000) := sin_encl2 _ (1485/512) (iadd (-6647453/2000000000) (4740576901/10000000000) (imul_nn (2318639331/10000000000) (477740061/2000000000) pt71.2 hd6.1 (by norm_num)) (imul_nx (-587969149/2500000000) (587969149/2500000000) pt71.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-10289056171/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8847163771/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-6647453/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4740576901/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-536775057/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-23039467/156250000) := imul_px (-536775057/2000000000) (-23039467/156250000) hp6 hc6 (by norm_num)
  have hi6 : (-433493/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (618283979/5000000000) := imul_px (-433493/500000000) (618283979/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (795999971/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4655275661/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-10626298223/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2188317069/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-2327637831/10000000000) (0) hM hS6 (by norm_num)
  have e2 := imul_px (-83844444729/5000000000) (-67883419077/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-1610325171/1000000000) (-69118401/78125000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (-186119778999/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (-15346114881/2000000000) := iadd (-186119778999/10000000000) (-15346114881/2000000000) (iadd (-170016527289/10000000000) (-67883419077/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (49385164867/10000000000) (14692567239/1000000000) hT hS6 (by norm_num)
  have f2 := imul_nx (0) (664143639/2500000000) hM hI6 (by norm_num)
  have f3 := icmul (-1300479/250000000) (1854851937/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (39309182563/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (2939553831/200000000) := isub (39309182563/10000000000) (2939553831/200000000) (isub (46728590311/10000000000) (14692567239/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (335484411/5000000000) hM hr6 (by norm_num)
  have u2 := imul_px (-17101901/1250000000) (243921617/125000000) hT hi6 (by norm_num)
  have hY := iadd (-17101901/1250000000) (10092349091/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-264706519/62500000) (-5717627727/2500000000) hT hr6 (by norm_num)
  have v2 := imul_nx (-30914199/1000000000) (433493/2000000000) hM hi6 (by norm_num)
  have hYI := isub (-8471042101/2000000000) (-11280684459/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-124637966821/500000000) (-300716281467/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (77552083333/10000000000) (39451388889/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (88682788393/2500000000) (83628189681/1250000000) hw hr6 (by norm_num)
  have g2 := imul_px (-17101901/1250000000) (243921617/125000000) hwi hi6 (by norm_num)
  have hZ := iadd (88648584591/2500000000) (86067405851/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-264706519/62500000) (-5717627727/5000000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (-308246632243/10000000000) (2161187447/10000000000) hw hi6 (by norm_num)
  have hZI := isub (-44514230487/10000000000) (296811376789/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-47821801681/2500000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (-33549560853/5000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2498580691/500000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (172277677037/10000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (33549560853/5000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_neg (d := (33549560853/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (2498580691/500000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (3/4) (1) (5681/360) (547037/2097152) (33549560853/5000000000) (2498580691/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (5681/360) ≤ t) (h4 : t ≤ (5093/320)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (5681/360) ≤ t ∧ t ≤ (5093/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp73 rp74 h1 h2
  have hx2r : (218764951819764363/20000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1765099295298163781/160000000000000000) := imul_nn (218764951819764363/20000000000000000) (1765099295298163781/160000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (4880737/1048576) (4979359/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (9629/2048) (49311/1048576) (by norm_num) hx2
  have hc2r : (-577525461/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (181535863/5000000000) := cos_encl2 _ (9629/2048) (isub (-577525461/10000000000) (181535863/5000000000) (imul_py (-13410773/1250000000) (-107167551/10000000000) pt72.1 hd2.1 (by norm_num)) (imul_nx (-470239277/10000000000) (470239277/10000000000) pt72.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-10004469777/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-311978821/312500000) := sin_encl2 _ (9629/2048) (iadd (-10004469777/10000000000) (-311978821/312500000) (imul_py (-2499856117/2500000000) (-9988367581/10000000000) pt72.2 hd2.1 (by norm_num)) (imul_nx (-5045309/10000000000) (5045309/10000000000) pt72.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-577525461/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (181535863/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-10004469777/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-311978821/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-408372267/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (256730541/10000000000) := imul_px (-408372267/10000000000) (256730541/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-707423009/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2968058779/5000000000) := imul_px (-707423009/1000000000) (-2968058779/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (9591627733/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (10256730541/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-707423009/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2968058779/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp76 rp77 h1 h2
  have hx3r : (3120608205959119109/180000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (5595232386191211907/320000000000000000) := imul_nn (3120608205959119109/180000000000000000) (5595232386191211907/320000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (312629/65536) (322379/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (4961/1024) (4875/65536) (by norm_num) hx3
  have hc3r : (289252017/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (411375631/2000000000) := cos_encl2 _ (4961/1024) (isub (289252017/5000000000) (411375631/2000000000) (imul_nn (164483219/1250000000) (1319516437/10000000000) pt75.1 hd3.1 (by norm_num)) (imul_nx (-368680859/5000000000) (368680859/5000000000) pt75.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-10010715883/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9786982291/10000000000) := sin_encl2 _ (4961/1024) (iadd (-10010715883/10000000000) (-9786982291/10000000000) (imul_py (-1982512309/2000000000) (-9885136629/10000000000) pt75.2 hd3.1 (by norm_num)) (imul_px (-49077169/5000000000) (49077169/5000000000) pt75.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (289252017/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (411375631/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-10010715883/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9786982291/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (63446157/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1187539503/10000000000) := imul_nn (63446157/2500000000) (1187539503/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5779691197/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2146731497/5000000000) := imul_px (-5779691197/10000000000) (-2146731497/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (9845412361/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2861067511/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-12853921287/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-1278697569/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp79 rp80 h1 h2
  have hx4r : (1312589710919466733/60000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (353019859059406627/16000000000000000) := imul_nn (1312589710919466733/60000000000000000) (353019859059406627/16000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (3173973/1048576) (3370411/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (6391/2048) (98219/1048576) (by norm_num) hx4
  have hc4r : (-5008727401/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2483570263/2500000000) := cos_encl2 _ (6391/2048) (isub (-5008727401/5000000000) (-2483570263/2500000000) (imul_py (-2499449443/2500000000) (-4976969041/5000000000) pt78.1 hd4.1 (by norm_num)) (imul_px (-1965703/1000000000) (1965703/1000000000) pt78.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-727547283/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1146339539/10000000000) := sin_encl2 _ (6391/2048) (iadd (-727547283/10000000000) (1146339539/10000000000) (imul_nn (104467907/5000000000) (104928221/5000000000) pt78.2 hd4.1 (by norm_num)) (imul_nx (-936483097/10000000000) (936483097/10000000000) pt78.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-5008727401/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2483570263/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-727547283/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1146339539/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1252182149/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-439037151/1250000000) := imul_px (-1252182149/2500000000) (-439037151/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-363773729/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (573169907/10000000000) := imul_px (-363773729/10000000000) (573169907/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (967336753/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1982993209/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1652211877/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1931282129/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp82 rp83 h1 h2
  have hx5r : (3047738926844273909/120000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (819686728803140407/32000000000000000) := imul_nn (3047738926844273909/120000000000000000) (819686728803140407/32000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (277449/1048576) (505911/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (765/2048) (114231/1048576) (by norm_num) hx5
  have hc5r : (8857655713/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9707960491/10000000000) := cos_encl2 _ (765/2048) (isub (8857655713/10000000000) (9707960491/10000000000) (imul_nn (9255184649/10000000000) (1862086311/2000000000) pt81.1 hd5.1 (by norm_num)) (imul_px (-49691117/1250000000) (49691117/1250000000) pt81.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (326645869/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2331680789/5000000000) := sin_encl2 _ (765/2048) (iadd (326645869/1250000000) (2331680789/5000000000) (imul_nn (1813718823/5000000000) (912272721/2500000000) pt81.2 hd5.1 (by norm_num)) (imul_px (-507135347/5000000000) (507135347/5000000000) pt81.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (8857655713/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (9707960491/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (326645869/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2331680789/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (662263851/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (4341533601/10000000000) := imul_nn (662263851/2500000000) (4341533601/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (781518751/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (521379877/2500000000) := imul_nn (781518751/10000000000) (521379877/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (7485739169/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (12273506437/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-2487235253/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-7570891137/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp85 rp86 h1 h2
  have hx6r : (10178985544679274401/360000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1825086195356603377/64000000000000000) := imul_nn (10178985544679274401/360000000000000000) (1825086195356603377/64000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (3294763/1048576) (3548629/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6683/2048) (126933/1048576) (by norm_num) hx6
  have hc6r : (-10072995999/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706614609/10000000000) := cos_encl2 _ (6683/2048) (isub (-10072995999/10000000000) (-9706614609/10000000000) (imul_py (-4963084623/5000000000) (-4926720681/5000000000) pt84.1 hd6.1 (by norm_num)) (imul_nx (-146826753/10000000000) (146826753/10000000000) pt84.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-603626387/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1219323/5000000000) := sin_encl2 _ (6683/2048) (iadd (-603626387/2500000000) (-1219323/5000000000) (imul_py (-1212915543/10000000000) (-1204028651/10000000000) pt84.2 hd6.1 (by norm_num)) (imul_nx (-240318001/2000000000) (240318001/2000000000) pt84.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-10072995999/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9706614609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-603626387/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1219323/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-4112284747/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1265971963/5000000000) := imul_px (-4112284747/10000000000) (-1265971963/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-492859043/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-318057/5000000000) := imul_px (-492859043/5000000000) (-318057/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1686727211/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (9741562511/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-13421894351/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-7571527251/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp88 rp89 h1 h2
  have hx7r : (11054715556777927099/360000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2477630097285811743/80000000000000000) := imul_nn (11054715556777927099/360000000000000000) (2477630097285811743/80000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2922627/524288) (3060605/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (5843/1024) (68989/524288) (by norm_num) hx7
  have hc7r : (7589802791/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9098278923/10000000000) := cos_encl2 _ (5843/1024) (isub (7589802791/10000000000) (9098278923/10000000000) (imul_nn (8307764779/10000000000) (1676063387/2000000000) pt87.1 hd7.1 (by norm_num)) (imul_nx (-179490497/2500000000) (179490497/2500000000) pt87.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-3279474279/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4306245633/10000000000) := sin_encl2 _ (5843/1024) (iadd (-3279474279/5000000000) (-4306245633/10000000000) (imul_py (-2728107773/5000000000) (-1081795729/2000000000) pt87.2 hd7.1 (by norm_num)) (imul_px (-275683253/2500000000) (275683253/2500000000) pt87.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (7589802791/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (9098278923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-3279474279/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4306245633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (55113337/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1719413749/5000000000) := imul_nn (55113337/312500000) (1719413749/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-309881309/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-200126679/2000000000) := imul_px (-309881309/1250000000) (-200126679/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (2568540603/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13180390009/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-15900944823/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-4286080323/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp91 rp92 h1 h2
  have hx8r : (11813307398277836581/360000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (10590595771779942611/320000000000000000) := imul_nn (11813307398277836581/360000000000000000) (10590595771779942611/320000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 5 (1466363/1048576) (1761285/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (197/128) (147461/1048576) (by norm_num) hx8
  have hc8r : (-1091442071/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1722874657/10000000000) := cos_encl2 _ (197/128) (isub (-1091442071/10000000000) (1722874657/10000000000) (imul_nn (314147577/10000000000) (317285009/10000000000) pt90.1 hd8.1 (by norm_num)) (imul_px (-87849353/625000000) (87849353/625000000) pt90.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (9851511651/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5019792481/5000000000) := sin_encl2 _ (197/128) (iadd (9851511651/10000000000) (5019792481/5000000000) (imul_nn (9896131369/10000000000) (2498741311/2500000000) pt90.2 hd8.1 (by norm_num)) (imul_px (-22309859/5000000000) (22309859/5000000000) pt90.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1091442071/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (1722874657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (9851511651/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (5019792481/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-385883201/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (609128423/10000000000) := imul_px (-385883201/10000000000) (609128423/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2071023917/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3549530739/10000000000) := imul_nn (2071023917/10000000000) (3549530739/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (950239601/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (430922451/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-6914960453/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-5022629907/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp94 rp95 h1 h2
  have hx9r : (3120608205960437101/90000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (11190464772377906323/320000000000000000) := imul_nn (3120608205960437101/90000000000000000) (11190464772377906323/320000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 5 (426933/131072) (465867/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (6975/2048) (19467/131072) (by norm_num) hx9
  have hc9r : (-78444517/78125000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9158830791/10000000000) := cos_encl2 _ (6975/2048) (isub (-78444517/78125000) (-9158830791/10000000000) (imul_py (-9653097973/10000000000) (-4773315497/5000000000) pt93.1 hd9.1 (by norm_num)) (imul_nx (-387800203/10000000000) (387800203/10000000000) pt93.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-202238217/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1148582317/10000000000) := sin_encl2 _ (6975/2048) (iadd (-202238217/500000000) (-1148582317/10000000000) (imul_py (-2611072489/10000000000) (-322784271/1250000000) pt93.2 hd9.1 (by norm_num)) (imul_nx (-1433691851/10000000000) (1433691851/10000000000) pt93.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-78444517/78125000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9158830791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-202238217/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1148582317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-669393531/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-344261/1953125) := imul_px (-669393531/2000000000) (-344261/1953125) hp9 hc9 (by norm_num)
  have hi9 : (-1348255423/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-221044583/10000000000) := imul_px (-1348255423/10000000000) (-221044583/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (28084607/200000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (375840691/312500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-15178176329/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-524367449/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-375840691/625000000) (-351057587/10000000000) hM hS9 (by norm_num)
  have e2 := imul_px (-241570162637/10000000000) (-20687024151/2500000000) hT hI9 (by norm_num)
  have e3 := icmul (-6024541779/2000000000) (-3098349/1953125) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (-69426580647/2500000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (-98962701071/10000000000) := iadd (-69426580647/2500000000) (-98962701071/10000000000) (iadd (-247583613693/10000000000) (-83099154191/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (443190701/200000000) (191415663927/10000000000) hT hS9 (by norm_num)
  have f2 := imul_nx (655459311/5000000000) (1517817633/2000000000) hM hI9 (by norm_num)
  have f3 := icmul (-12134298807/10000000000) (-1989401247/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (4139962033/2500000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (12639940257/625000000) := isub (4139962033/2500000000) (12639940257/625000000) (isub (2914089377/2000000000) (38020949061/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (344261/7812500) (418370957/2500000000) hM hr9 (by norm_num)
  have u2 := imul_px (-21458327717/10000000000) (-1744103161/5000000000) hT hi9 (by norm_num)
  have hY := iadd (-21017673637/10000000000) (-907361247/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10653816417/2000000000) (-695376619/250000000) hT hr9 (by norm_num)
  have v2 := imul_nx (11052229/2000000000) (21066491/312500000) hM hi9 (by norm_num)
  have hYI := isub (-53943209797/10000000000) (-5574065181/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2536821191407/10000000000) (-2491509336419/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (5093/640) hT h2s (by norm_num)
  have g1 := imul_nx (21957875089/500000000) (106133230927/1250000000) hw hr9 (by norm_num)
  have g2 := imul_px (-10729163859/10000000000) (0) hwi hi9 (by norm_num)
  have hZ := iadd (428428337921/10000000000) (106133230927/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-26634541043/10000000000) (0) hwi hr9 (by norm_num)
  have g4 := imul_nx (5507346423/1000000000) (6840565857/200000000) hw hi9 (by norm_num)
  have hZI := isub (-368662833893/10000000000) (-5507346423/1000000000) g3 g4 (by norm_num)
  have hPR2 : (-272832032287/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (-40296071721/5000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1083258653/400000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (28587588691/1250000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (40296071721/5000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_neg (d := (40296071721/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (1083258653/400000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (1/2) (3/4) (5093/320) (699051/2097152) (40296071721/5000000000) (1083258653/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

end RB2_H1_c7
end EM

#print axioms EM.RB2_H1_c7.tile0
#print axioms EM.RB2_H1_c7.tile1
#print axioms EM.RB2_H1_c7.tile2
#print axioms EM.RB2_H1_c7.tile3
#print axioms EM.RB2_H1_c7.tile4
#print axioms EM.RB2_H1_c7.tile5
#print axioms EM.RB2_H1_c7.tile6
#print axioms EM.RB2_H1_c7.tile7
