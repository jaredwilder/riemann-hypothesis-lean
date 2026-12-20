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
namespace RB2_H1_c8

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

theorem pt0 : ((829258379/10000000000) ≤ Real.cos (9821/2048) ∧ Real.cos (9821/2048) ≤ (41462919/500000000)) ∧ ((-2491389303/2500000000) ≤ Real.sin (9821/2048) ∧ Real.sin (9821/2048) ≤ (-9965557211/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 3 4 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 2 4 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2771004623/10000000000) ≤ Real.cos (5113/1024) ∧ Real.cos (5113/1024) ≤ (173187789/625000000)) ∧ ((-4804204757/5000000000) ≤ Real.sin (5113/1024) ∧ Real.sin (5113/1024) ≤ (-9608409513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 3 4 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 2 4 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-2465623889/2500000000) ≤ Real.cos (3387/1024) ∧ Real.cos (3387/1024) ≤ (-1972499111/2000000000)) ∧ ((-1652628637/10000000000) ≤ Real.sin (3387/1024) ∧ Real.sin (3387/1024) ≤ (-413157159/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 3 4 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 2 4 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((2075529793/2500000000) ≤ Real.cos (1211/2048) ∧ Real.cos (1211/2048) ≤ (8302119173/10000000000)) ∧ ((55744791/100000000) ≤ Real.sin (1211/2048) ∧ Real.sin (1211/2048) ≤ (5574479101/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 3 4 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 2 4 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-9345590991/10000000000) ≤ Real.cos (7179/2048) ∧ Real.cos (7179/2048) ≤ (-934559099/1000000000)) ∧ ((-889519851/2500000000) ≤ Real.sin (7179/2048) ∧ Real.sin (7179/2048) ≤ (-3558079403/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 3 4 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 2 4 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((2377805201/2500000000) ≤ Real.cos (12225/2048) ∧ Real.cos (12225/2048) ≤ (1902244161/2000000000)) ∧ ((-1544075679/5000000000) ≤ Real.sin (12225/2048) ∧ Real.sin (12225/2048) ≤ (-3088151357/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 3 4 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 2 4 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1234675723/5000000000) ≤ Real.cos (233/128) ∧ Real.cos (233/128) ≤ (-493870289/2000000000)) ∧ ((9690320089/10000000000) ≤ Real.sin (233/128) ∧ Real.sin (233/128) ≤ (969032009/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 3 4 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 2 4 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((90345763/2500000000) ≤ Real.cos (9725/2048) ∧ Real.cos (9725/2048) ≤ (361383053/10000000000)) ∧ ((-4996733991/5000000000) ≤ Real.sin (9725/2048) ∧ Real.sin (9725/2048) ≤ (-9993467981/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((256363321/1250000000) ≤ Real.cos (5037/1024) ∧ Real.cos (5037/1024) ≤ (2050906569/10000000000)) ∧ ((-9787429809/10000000000) ≤ Real.sin (5037/1024) ∧ Real.sin (5037/1024) ≤ (-611714363/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 4 4 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 3 4 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4986769771/5000000000) ≤ Real.cos (6583/2048) ∧ Real.cos (6583/2048) ≤ (-9973539541/10000000000)) ∧ ((-36349313/500000000) ≤ Real.sin (6583/2048) ∧ Real.sin (6583/2048) ≤ (-726986259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 4 4 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 3 4 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((8858739511/10000000000) ≤ Real.cos (247/512) ∧ Real.cos (247/512) ≤ (1107342439/1250000000)) ∧ ((4639260099/10000000000) ≤ Real.sin (247/512) ∧ Real.sin (247/512) ≤ (46392601/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 4 4 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 3 4 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((879259937/5000000000) ≤ Real.cos (10013/2048) ∧ Real.cos (10013/2048) ≤ (14068159/80000000)) ∧ ((-1230520773/1250000000) ≤ Real.sin (10013/2048) ∧ Real.sin (10013/2048) ≤ (-9844166183/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((4157108967/10000000000) ≤ Real.cos (10529/2048) ∧ Real.cos (10529/2048) ≤ (519638621/1250000000)) ∧ ((-9094968117/10000000000) ≤ Real.sin (10529/2048) ∧ Real.sin (10529/2048) ≤ (-2273742029/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((-9381583259/10000000000) ≤ Real.cos (3579/1024) ∧ Real.cos (3579/1024) ≤ (-4690791629/5000000000)) ∧ ((-1731032609/5000000000) ≤ Real.sin (3579/1024) ∧ Real.sin (3579/1024) ≤ (-3462065217/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((6905162797/10000000000) ≤ Real.cos (207/256) ∧ Real.cos (207/256) ≤ (3452581399/5000000000)) ∧ ((7233168513/10000000000) ≤ Real.sin (207/256) ∧ Real.sin (207/256) ≤ (3616584257/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((-128473489/156250000) ≤ Real.cos (3837/1024) ∧ Real.cos (3837/1024) ≤ (-1644460659/2000000000)) ∧ ((-5691548869/10000000000) ≤ Real.sin (3837/1024) ∧ Real.sin (3837/1024) ≤ (-1422887217/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((9986869183/10000000000) ≤ Real.cos (12763/2048) ∧ Real.cos (12763/2048) ≤ (156044831/156250000)) ∧ ((-51229279/1000000000) ≤ Real.sin (12763/2048) ∧ Real.sin (12763/2048) ≤ (-512292789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((534467389/2000000000) ≤ Real.cos (10205/2048) ∧ Real.cos (10205/2048) ≤ (1336168473/5000000000)) ∧ ((-1927263503/2000000000) ≤ Real.sin (10205/2048) ∧ Real.sin (10205/2048) ≤ (-4818158757/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((5456476851/10000000000) ≤ Real.cos (10833/2048) ∧ Real.cos (10833/2048) ≤ (1364119213/2500000000)) ∧ ((-8380146799/10000000000) ≤ Real.sin (10833/2048) ∧ Real.sin (10833/2048) ≤ (-4190073399/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((-8574328513/10000000000) ≤ Real.cos (7541/2048) ∧ Real.cos (7541/2048) ≤ (-133973883/156250000)) ∧ ((-5145958663/10000000000) ≤ Real.sin (7541/2048) ∧ Real.sin (7541/2048) ≤ (-2572979331/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((5183474727/10000000000) ≤ Real.cos (2101/2048) ∧ Real.cos (2101/2048) ≤ (647934341/1250000000)) ∧ ((1710340197/2000000000) ≤ Real.sin (2101/2048) ∧ Real.sin (2101/2048) ≤ (4275850493/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-3308677329/5000000000) ≤ Real.cos (4085/1024) ∧ Real.cos (4085/1024) ≤ (-6617354657/10000000000)) ∧ ((-749737403/1000000000) ≤ Real.sin (4085/1024) ∧ Real.sin (4085/1024) ≤ (-7497374029/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((391093081/400000000) ≤ Real.cos (433/2048) ∧ Real.cos (433/2048) ≤ (4888663513/5000000000)) ∧ ((131158841/625000000) ≤ Real.sin (433/2048) ∧ Real.sin (433/2048) ≤ (2098541457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((1108932291/5000000000) ≤ Real.cos (10109/2048) ∧ Real.cos (10109/2048) ≤ (2217864583/10000000000)) ∧ ((-1950190521/2000000000) ≤ Real.sin (10109/2048) ∧ Real.sin (10109/2048) ≤ (-2437738151/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((4820062287/10000000000) ≤ Real.cos (10681/2048) ∧ Real.cos (10681/2048) ≤ (301253893/625000000)) ∧ ((-1095209737/1250000000) ≤ Real.sin (10681/2048) ∧ Real.sin (10681/2048) ≤ (-1752335579/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-2254073101/2500000000) ≤ Real.cos (3675/1024) ∧ Real.cos (3675/1024) ≤ (-9016292403/10000000000)) ∧ ((-4325097837/10000000000) ≤ Real.sin (3675/1024) ∧ Real.sin (3675/1024) ≤ (-1081274459/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((6078227747/10000000000) ≤ Real.cos (1879/2048) ∧ Real.cos (1879/2048) ≤ (1519556937/2500000000)) ∧ ((1588145427/2000000000) ≤ Real.sin (1879/2048) ∧ Real.sin (1879/2048) ≤ (248147723/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((3558121033/10000000000) ≤ Real.cos (2599/512) ∧ Real.cos (2599/512) ≤ (1779060517/5000000000)) ∧ ((-9345575141/10000000000) ≤ Real.sin (2599/512) ∧ Real.sin (2599/512) ≤ (-467278757/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((6635838999/10000000000) ≤ Real.cos (11137/2048) ∧ Real.cos (11137/2048) ≤ (6635839/10000000)) ∧ ((-74810187/100000000) ≤ Real.sin (11137/2048) ∧ Real.sin (11137/2048) ≤ (-7481018699/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((-3732412641/5000000000) ≤ Real.cos (7925/2048) ∧ Real.cos (7925/2048) ≤ (-7464825281/10000000000)) ∧ ((-6654050159/10000000000) ≤ Real.sin (7925/2048) ∧ Real.sin (7925/2048) ≤ (-3327025079/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((3218021439/10000000000) ≤ Real.cos (1273/1024) ∧ Real.cos (1273/1024) ≤ (10056317/31250000)) ∧ ((591754337/625000000) ≤ Real.sin (1273/1024) ∧ Real.sin (1273/1024) ≤ (9468069393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-925231997/2000000000) ≤ Real.cos (4333/1024) ∧ Real.cos (4333/1024) ≤ (-289134999/625000000)) ∧ ((-4432793809/5000000000) ≤ Real.sin (4333/1024) ∧ Real.sin (4333/1024) ≤ (-8865587617/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((4417361021/10000000000) ≤ Real.cos (2647/512) ∧ Real.cos (2647/512) ≤ (2208680511/5000000000)) ∧ ((-8971450363/10000000000) ≤ Real.sin (2647/512) ∧ Real.sin (2647/512) ≤ (-4485725181/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((3834628693/5000000000) ≤ Real.cos (11441/2048) ∧ Real.cos (11441/2048) ≤ (7669257387/10000000000)) ∧ ((-320867929/500000000) ≤ Real.sin (11441/2048) ∧ Real.sin (11441/2048) ≤ (-6417358579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((-762190693/1250000000) ≤ Real.cos (2077/512) ∧ Real.cos (2077/512) ≤ (-6097525543/10000000000)) ∧ ((-1585183677/2000000000) ≤ Real.sin (2077/512) ∧ Real.sin (2077/512) ≤ (-495369899/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((1096379797/10000000000) ≤ Real.cos (187/128) ∧ Real.cos (187/128) ≤ (548189899/5000000000)) ∧ ((4969857929/5000000000) ≤ Real.sin (187/128) ∧ Real.sin (187/128) ≤ (9939715859/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-473937327/2000000000) ≤ Real.cos (9161/2048) ∧ Real.cos (9161/2048) ≤ (-1184843317/5000000000)) ∧ ((-9715172941/10000000000) ≤ Real.sin (9161/2048) ∧ Real.sin (9161/2048) ≤ (-485758647/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((798425221/2000000000) ≤ Real.cos (2623/512) ∧ Real.cos (2623/512) ≤ (1996063053/5000000000)) ∧ ((-1833716763/2000000000) ≤ Real.sin (2623/512) ∧ Real.sin (2623/512) ≤ (-4584291907/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((3586146569/5000000000) ≤ Real.cos (11289/2048) ∧ Real.cos (11289/2048) ≤ (7172293139/10000000000)) ∧ ((-3484186101/5000000000) ≤ Real.sin (11289/2048) ∧ Real.sin (11289/2048) ≤ (-6968372201/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((-1361828217/2000000000) ≤ Real.cos (8117/2048) ∧ Real.cos (8117/2048) ≤ (-1702285271/2500000000)) ∧ ((-7323632821/10000000000) ≤ Real.sin (8117/2048) ∧ Real.sin (8117/2048) ≤ (-366181641/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((2170052327/10000000000) ≤ Real.cos (2769/2048) ∧ Real.cos (2769/2048) ≤ (271256541/1250000000)) ∧ ((1952340881/2000000000) ≤ Real.sin (2769/2048) ∧ Real.sin (2769/2048) ≤ (4880852203/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (5093/320) ≤ t) (h4 : t ≤ (23113/1440)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (5093/320) ≤ t ∧ t ≤ (23113/1440) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1765099295293529151/160000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (8010355392151278121/720000000000000000) := imul_nn (1765099295293529151/160000000000000000) (8010355392151278121/720000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2489587/524288) (2538765/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (9821/2048) (24589/524288) (by norm_num) hx2
  have hc2r : (45120471/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (81040061/625000000) := cos_encl2 _ (9821/2048) (isub (45120471/1250000000) (81040061/625000000) (imul_nn (207086591/2500000000) (41462919/500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-116845649/2500000000) (116845649/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-10004449261/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9915705087/10000000000) := sin_encl2 _ (9821/2048) (iadd (-10004449261/10000000000) (-9915705087/10000000000) (imul_py (-2491389303/2500000000) (-622162321/625000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-38892049/10000000000) (38892049/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (45120471/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (81040061/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-10004449261/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9915705087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (21463029/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (229215961/2500000000) := imul_nn (21463029/1000000000) (229215961/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-7074215583/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-5895912149/10000000000) := imul_px (-7074215583/10000000000) (-5895912149/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1021463029/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2729215961/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-7074215583/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-5895912149/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (2797616193090968777/160000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (25392225828006573887/1440000000000000000) := imul_nn (2797616193090968777/160000000000000000) (25392225828006573887/1440000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (5157661/1048576) (5313763/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5113/1024) (78051/1048576) (by norm_num) hx3
  have hc3r : (2048123891/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (871552209/2500000000) := cos_encl2 _ (5113/1024) (isub (2048123891/10000000000) (871552209/2500000000) (imul_nn (2763328103/10000000000) (173187789/625000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-178801053/2500000000) (178801053/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2453667473/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4687765469/5000000000) := sin_encl2 _ (5113/1024) (iadd (-2453667473/2500000000) (-4687765469/5000000000) (imul_py (-4804204757/5000000000) (-2395447829/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-103130189/5000000000) (103130189/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2048123891/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (871552209/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2453667473/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4687765469/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (35939757/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1006382099/5000000000) := imul_nn (35939757/400000000) (1006382099/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2833251979/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2056481453/5000000000) := imul_px (-2833251979/5000000000) (-2056481453/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2222624843/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6464814021/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-12740719541/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-2001775011/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (3530198590589426547/160000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1602071078429229407/72000000000000000) := imul_nn (3530198590589426547/160000000000000000) (1602071078429229407/72000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (421239/131072) (445833/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (3387/1024) (12297/131072) (by norm_num) hx4
  have hc4r : (-1252192871/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4832021793/5000000000) := cos_encl2 _ (3387/1024) (isub (-1252192871/1250000000) (-4832021793/5000000000) (imul_py (-2465623889/2500000000) (-4909545499/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-38761853/2500000000) (38761853/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-6444787/25000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-360034651/5000000000) := sin_encl2 _ (3387/1024) (iadd (-6444787/25000000) (-360034651/5000000000) (imul_py (-1652628637/10000000000) (-329071093/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-925286163/10000000000) (925286163/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-1252192871/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4832021793/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-6444787/25000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-360034651/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-5008772679/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1708376939/5000000000) := imul_px (-5008772679/10000000000) (-1708376939/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-322239427/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-254582831/10000000000) := imul_px (-322239427/2500000000) (-254582831/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (381521971/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2378218541/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-14029677249/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5131728943/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (8196867288022119531/320000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (3719893847010992387/144000000000000000) := imul_nn (8196867288022119531/320000000000000000) (3719893847010992387/144000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (252951/524288) (367081/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1211/2048) (57065/524288) (by norm_num) hx5
  have hc5r : (1911550087/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1781772273/2000000000) := cos_encl2 _ (1211/2048) (isub (1911550087/2500000000) (1781772273/2000000000) (imul_nn (412647127/500000000) (8302119173/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37921387/625000000) (37921387/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (927566603/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6478105411/10000000000) := sin_encl2 _ (1211/2048) (iadd (927566603/2000000000) (6478105411/10000000000) (imul_nn (221658373/400000000) (5574479101/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-90362631/1000000000) (90362631/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1911550087/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1781772273/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (927566603/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (6478105411/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (71460811/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (3984165469/10000000000) := imul_nn (71460811/312500000) (3984165469/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1387034787/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2897097937/10000000000) := imul_nn (1387034787/10000000000) (2897097937/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (524443593/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (13497039633/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-6321321231/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-7366359949/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (9125430976773727253/320000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (8282587322457721157/288000000000000000) := imul_nn (9125430976773727253/320000000000000000) (8282587322457721157/288000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (887155/262144) (950669/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (7179/2048) (31757/262144) (by norm_num) hx6
  have hc6r : (-4888314309/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-353839071/400000000) := cos_encl2 _ (7179/2048) (isub (-4888314309/5000000000) (-353839071/400000000) (imul_py (-9345590991/10000000000) (-4638507201/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-431037627/10000000000) (431037627/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4690235521/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299976827/1250000000) := sin_encl2 _ (7179/2048) (iadd (-4690235521/10000000000) (-299976827/1250000000) (imul_py (-889519851/2500000000) (-3531970733/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1132156117/10000000000) (1132156117/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-4888314309/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-353839071/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4690235521/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-299976827/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3991293231/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-36053889/156250000) := imul_px (-3991293231/10000000000) (-36053889/156250000) hp6 hc6 (by norm_num)
  have hi6 : (-1914781263/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-156496273/2500000000) := imul_px (-1914781263/10000000000) (-156496273/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (4399804257/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (11189590737/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-582296949/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-7992345041/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (9910520389133952247/320000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3747985106261336921/120000000000000000) := imul_nn (9910520389133952247/320000000000000000) (3747985106261336921/120000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (6121201/1048576) (6397199/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (12225/2048) (137999/1048576) (by norm_num) hx7
  have hc7r : (9022433279/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (619852523/625000000) := cos_encl2 _ (12225/2048) (isub (9022433279/10000000000) (619852523/625000000) (imul_nn (4714426421/5000000000) (1902244161/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-406419563/10000000000) (406419563/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-2169943027/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1809673013/10000000000) := sin_encl2 _ (12225/2048) (iadd (-2169943027/5000000000) (-1809673013/10000000000) (imul_py (-1544075679/5000000000) (-3061407709/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-156466837/1250000000) (156466837/1250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (9022433279/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (619852523/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-2169943027/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1809673013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (2096524169/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (937129283/2500000000) := imul_nn (2096524169/10000000000) (937129283/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (-820161683/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-420509977/10000000000) := imul_px (-820161683/5000000000) (-420509977/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3248164213/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14938107869/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-16197747091/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-4206427509/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (10590595771770642793/320000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (48062132352866643151/1440000000000000000) := imul_nn (10590595771770642793/320000000000000000) (48062132352866643151/1440000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 5 (880637/524288) (1028099/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (233/128) (73731/524288) (by norm_num) hx8
  have hc8r : (-1916054079/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1082176551/10000000000) := cos_encl2 _ (233/128) (isub (-1916054079/5000000000) (-1082176551/10000000000) (imul_py (-1234675723/5000000000) (-2444933263/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-170344589/1250000000) (170344589/1250000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (9247230681/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10037586767/10000000000) := sin_encl2 _ (233/128) (iadd (9247230681/10000000000) (10037586767/10000000000) (imul_nn (4797248679/5000000000) (969032009/1000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-347266677/10000000000) (347266677/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1916054079/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1082176551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (9247230681/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (10037586767/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1354855381/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-227499453/10000000000) := imul_px (-1354855381/10000000000) (-227499453/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1943989571/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (354882427/1000000000) := imul_nn (1943989571/10000000000) (354882427/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (1028294609/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (459706513/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-178171969/125000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1216007687/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-459706513/625000000) (-1285368261/10000000000) hM hS8 (by norm_num)
  have e2 := imul_px (-228782706639/10000000000) (-77414089373/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1354855381/1250000000) (-227499453/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (-49395370779/2000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (-40259726629/5000000000) := iadd (-49395370779/2000000000) (-40259726629/5000000000) (iadd (-236138010847/10000000000) (-39349728817/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (81829756931/10000000000) (118057740389/5000000000) hT hS8 (by norm_num)
  have f2 := imul_nx (1216007687/10000000000) (178171969/250000000) hM hI8 (by norm_num)
  have f3 := icmul (1943989571/1250000000) (354882427/125000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (46312284011/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (219347556523/10000000000) := isub (46312284011/10000000000) (219347556523/10000000000) (isub (74702878171/10000000000) (234899473091/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (56874863/10000000000) (677427691/10000000000) hM hr8 (by norm_num)
  have u2 := imul_nn (6187961803/2000000000) (11392218799/2000000000) hT hi8 (by norm_num)
  have hY := iadd (15498341939/5000000000) (28819260843/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-21746369737/10000000000) (-3620795981/10000000000) hT hr8 (by norm_num)
  have v2 := imul_py (-354882427/2000000000) (-30374837/625000000) hM hi8 (by norm_num)
  have hYI := isub (-4252074469/2000000000) (-923191923/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-257999792149/1000000000) (-1267160595703/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (80253472223/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (57655668477/10000000000) (34955240669/1000000000) hw hr8 (by norm_num)
  have g2 := imul_nn (0) (14240273499/5000000000) hwi hi8 (by norm_num)
  have hZ := iadd (57655668477/10000000000) (47254119211/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-10873184869/10000000000) (0) hwi hr8 (by norm_num)
  have g4 := imul_py (-457797962017/5000000000) (-98533879313/2000000000) hw hi8 (by norm_num)
  have hZI := isub (30112263231/625000000) (457797962017/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-275195534859/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (-92079951929/10000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6531773309/1250000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (239515200239/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (92079951929/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_neg (d := (92079951929/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (6531773309/1250000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (1/2) (3/4) (23113/1440) (1482911/4194304) (92079951929/10000000000) (6531773309/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (5681/360) ≤ t) (h4 : t ≤ (23113/1440)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (5681/360) ≤ t ∧ t ≤ (23113/1440) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp22 rp23 h1 h2
  have hx2r : (218764951819764363/20000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (8010355392151278121/720000000000000000) := imul_nn (218764951819764363/20000000000000000) (8010355392151278121/720000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2440435/524288) (2538765/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (9725/2048) (49165/524288) (by norm_num) hx2
  have hc2r : (-115468263/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (129851847/1000000000) := cos_encl2 _ (9725/2048) (isub (-115468263/2000000000) (129851847/1000000000) (imul_nn (179897051/5000000000) (361383053/10000000000) pt21.1 hd2.1 (by norm_num)) (imul_nx (-937135417/10000000000) (937135417/10000000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2506839151/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9915639517/10000000000) := sin_encl2 _ (9725/2048) (iadd (-2506839151/2500000000) (-9915639517/10000000000) (imul_py (-4996733991/5000000000) (-9949528139/10000000000) pt21.2 hd2.1 (by norm_num)) (imul_px (-16944311/5000000000) (16944311/5000000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-115468263/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (129851847/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2506839151/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9915639517/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-343289293/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (77210391/1000000000) := imul_px (-343289293/10000000000) (77210391/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-745287939/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-309863661/625000000) := imul_px (-745287939/1250000000) (-309863661/625000000) hp2 hs2 (by norm_num)
  have hS2 : (9656710707/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1077210391/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-745287939/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-309863661/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp25 rp26 h1 h2
  have hx3r : (3120608205959119109/180000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (25392225828006573887/1440000000000000000) := imul_nn (3120608205959119109/180000000000000000) (25392225828006573887/1440000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (312629/65536) (332107/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5037/1024) (9739/65536) (by norm_num) hx3
  have hc3r : (14344913/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3505370969/10000000000) := cos_encl2 _ (5037/1024) (isub (14344913/250000000) (3505370969/10000000000) (imul_nn (50706523/250000000) (2050906569/10000000000) pt24.1 hd3.1 (by norm_num)) (imul_nx (-3636161/25000000) (3636161/25000000) pt24.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-10092205491/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2343645883/2500000000) := sin_encl2 _ (5037/1024) (iadd (-10092205491/10000000000) (-2343645883/2500000000) (imul_py (-9787429809/10000000000) (-4839679607/5000000000) pt24.2 hd3.1 (by norm_num)) (imul_px (-152387841/5000000000) (152387841/5000000000) pt24.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (14344913/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3505370969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-10092205491/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2343645883/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (95632713/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (768888219/5000000000) := imul_nn (95632713/5000000000) (768888219/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2213682367/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-3124859873/10000000000) := imul_px (-2213682367/5000000000) (-3124859873/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (9847976133/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3077470087/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-5194834123/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-8082678449/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4r : (1312589710919466733/60000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1602071078429229407/72000000000000000) := imul_nn (1312589710919466733/60000000000000000) (1602071078429229407/72000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (3173973/1048576) (3567019/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (6583/2048) (196523/1048576) (by norm_num) hx4
  have hc4r : (-2021958107/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-483106199/500000000) := cos_encl2 _ (6583/2048) (isub (-2021958107/2000000000) (-483106199/500000000) (imul_py (-4986769771/5000000000) (-9798374973/10000000000) pt27.1 hd4.1 (by norm_num)) (imul_nx (-136250993/10000000000) (136250993/10000000000) pt27.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1298108223/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (36094123/312500000) := sin_encl2 _ (6583/2048) (iadd (-1298108223/5000000000) (36094123/312500000) (imul_py (-36349313/500000000) (-2856873/40000000) pt27.2 hd4.1 (by norm_num)) (imul_nx (-934615093/5000000000) (934615093/5000000000) pt27.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2021958107/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-483106199/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1298108223/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (36094123/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-446794021/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-2415529843/10000000000) := imul_px (-446794021/1250000000) (-2415529843/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-917901499/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (51044819/1250000000) := imul_px (-917901499/10000000000) (51044819/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (1254724793/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1978870101/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2261513949/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-7674319897/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp31 rp32 h1 h2
  have hx5r : (3047738926844273909/120000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (3719893847010992387/144000000000000000) := imul_nn (3047738926844273909/120000000000000000) (3719893847010992387/144000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (277855/1048576) (733857/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (247/512) (228001/1048576) (by norm_num) hx5
  have hc5r : (7640566061/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9867494187/10000000000) := cos_encl2 _ (247/512) (isub (7640566061/10000000000) (9867494187/10000000000) (imul_nn (270291273/312500000) (1107342439/1250000000) pt30.1 hd5.1 (by norm_num)) (imul_px (-40350187/400000000) (40350187/400000000) pt30.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (2603356163/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1641373221/2500000000) := sin_encl2 _ (247/512) (iadd (2603356163/10000000000) (1641373221/2500000000) (imul_nn (4529588947/10000000000) (46392601/100000000) pt30.2 hd5.1 (by norm_num)) (imul_px (-120389549/625000000) (120389549/625000000) pt30.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (7640566061/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (9867494187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (2603356163/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1641373221/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (152811221/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2951070317/10000000000) := imul_nn (152811221/1000000000) (2951070317/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (520670891/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1963541179/10000000000) := imul_nn (520670891/10000000000) (1963541179/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (312069447/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (6422710411/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-5393449427/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-2855389359/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-1605677603/5000000000) (0) hM hS5 (by norm_num)
  have e2 := imul_px (-173137217509/10000000000) (-11264907603/1250000000) hT hI5 (by norm_num)
  have e3 := icmul (152811221/200000000) (2951070317/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (-33741602333/2000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (-75363909239/10000000000) := iadd (-33741602333/2000000000) (-75363909239/10000000000) (iadd (-35269714543/2000000000) (-11264907603/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (123115731139/10000000000) (1649423397/80000000) hT hS5 (by norm_num)
  have f2 := imul_nx (0) (1348362357/5000000000) hM hI5 (by norm_num)
  have f3 := icmul (520670891/2000000000) (1963541179/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (11060130053/1000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (20357457017/1000000000) := isub (11060130053/1000000000) (20357457017/1000000000) (isub (4816760257/400000000) (1649423397/80000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-36888379/500000000) (0) hM hr5 (by norm_num)
  have u2 := imul_nn (8216475921/10000000000) (15758099747/5000000000) hT hi5 (by norm_num)
  have hY := iadd (7478708341/10000000000) (15758099747/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (192915677/80000000) (47366727943/10000000000) hT hr5 (by norm_num)
  have v2 := imul_py (-98177059/2000000000) (0) hM hi5 (by norm_num)
  have hYI := isub (192915677/80000000) (23928806619/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-257874792149/1000000000) (-2490259336419/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (78902777777/10000000000) (32101388889/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-380503322307/5000000000) (-95134892451/2500000000) hw hr5 (by norm_num)
  have g2 := imul_nn (102705949/250000000) (15758099747/5000000000) hwi hi5 (by norm_num)
  have hZ := iadd (-378449203327/5000000000) (-34902337031/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3014307453/2500000000) (47366727943/10000000000) hwi hr5 (by norm_num)
  have g4 := imul_py (-506347773411/10000000000) (-129660554751/10000000000) hw hi5 (by norm_num)
  have hZI := isub (141717784563/10000000000) (276857250677/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-197081084857/10000000000) ≤ PRe2 5 σ t ∧ PRe2 5 σ t ≤ (-4246015979/500000000) := PRe2_encl 5 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (89034456987/10000000000) ≤ PIm2 5 σ t ∧ PIm2 5 σ t ≤ (200745915381/10000000000) := PIm2_encl 5 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4246015979/500000000)^2 ≤ PRe2 5 σ t ^ 2 := sq_lo_neg (d := (4246015979/500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (89034456987/10000000000)^2 ≤ PIm2 5 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 5 σ t (3/4) (1) (23113/1440) (627195/2097152) (4246015979/500000000) (89034456987/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (23113/1440) ≤ t) (h4 : t ≤ (9323/576)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (23113/1440) ≤ t ∧ t ≤ (9323/576) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (890039488014471699/80000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3231105582184327691/288000000000000000) := imul_nn (890039488014471699/80000000000000000) (3231105582184327691/288000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (5077527/1048576) (5175785/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (10013/2048) (49129/1048576) (by norm_num) hx2
  have hc2r : (1295360351/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1109874619/5000000000) := cos_encl2 _ (10013/2048) (isub (1295360351/10000000000) (1109874619/5000000000) (imul_nn (878294857/5000000000) (14068159/80000000) pt33.1 hd2.1 (by norm_num)) (imul_nx (-461229363/10000000000) (461229363/10000000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-9926558231/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9750969131/10000000000) := sin_encl2 _ (10013/2048) (iadd (-9926558231/10000000000) (-9750969131/10000000000) (imul_py (-1230520773/1250000000) (-4916680589/5000000000) pt33.2 hd2.1 (by norm_num)) (imul_px (-82392047/10000000000) (82392047/10000000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (1295360351/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1109874619/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-9926558231/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9750969131/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (770225693/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1569600109/10000000000) := imul_nn (770225693/10000000000) (1569600109/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-3509569147/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2898979793/5000000000) := imul_px (-3509569147/5000000000) (-2898979793/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (10770225693/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (11569600109/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-3509569147/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2898979793/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (12696112913982242557/720000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (10242362367261077677/576000000000000000) := imul_nn (12696112913982242557/720000000000000000) (10242362367261077677/576000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1328209/262144) (1367215/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (10529/2048) (19503/262144) (by norm_num) hx3
  have hc3r : (433619527/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4833756777/10000000000) := cos_encl2 _ (10529/2048) (isub (433619527/1250000000) (4833756777/10000000000) (imul_nn (165824161/400000000) (519638621/1250000000) pt34.1 hd3.1 (by norm_num)) (imul_nx (-676647809/10000000000) (676647809/10000000000) pt34.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-117553111/125000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8760516717/10000000000) := sin_encl2 _ (10529/2048) (iadd (-117553111/125000000) (-8760516717/10000000000) (imul_py (-9094968117/10000000000) (-226744937/250000000) pt34.2 hd3.1 (by norm_num)) (imul_px (-309280763/10000000000) (309280763/10000000000) pt34.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (433619527/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4833756777/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-117553111/125000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8760516717/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1521800561/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2790771591/10000000000) := imul_nn (1521800561/10000000000) (2790771591/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5429547207/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-192158079/500000000) := imul_px (-5429547207/10000000000) (-192158079/500000000) hp3 hs3 (by norm_num)
  have hS3 : (6146013127/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (143603717/100000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-12448685501/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-4820560583/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (5340236928090412709/240000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (646221116436451597/28800000000000000) := imul_nn (5340236928090412709/240000000000000000) (646221116436451597/28800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (3566657/1048576) (3763135/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3579/1024) (98239/1048576) (by norm_num) hx4
  have hc4r : (-606621079/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4508028047/5000000000) := cos_encl2 _ (3579/1024) (isub (-606621079/625000000) (-4508028047/5000000000) (imul_py (-9381583259/10000000000) (-9340410099/10000000000) pt35.1 hd4.1 (by norm_num)) (imul_nx (-64870801/2000000000) (64870801/2000000000) pt35.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-542625887/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1283964649/5000000000) := sin_encl2 _ (3579/1024) (iadd (-542625887/1250000000) (-1283964649/5000000000) (imul_py (-1731032609/5000000000) (-430858897/1250000000) pt35.2 hd4.1 (by norm_num)) (imul_nx (-439470939/5000000000) (439470939/5000000000) pt35.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-606621079/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4508028047/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-542625887/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1283964649/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-485296979/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-3187655803/10000000000) := imul_px (-485296979/1000000000) (-3187655803/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1085252033/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-907899711/10000000000) := imul_px (-1085252033/5000000000) (-907899711/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (464941029/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (11172715897/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-14619189567/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-10549020877/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (12399646156689262957/480000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1500478965763141177/57600000000000000) := imul_nn (12399646156689262957/480000000000000000) (1500478965763141177/57600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (91731/131072) (120237/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (207/256) (14253/131072) (by norm_num) hx5
  have hc5r : (6077789337/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (307668411/400000000) := cos_encl2 _ (207/256) (isub (6077789337/10000000000) (307668411/400000000) (imul_nn (3432168407/5000000000) (3452581399/5000000000) pt36.1 hd5.1 (by norm_num)) (imul_px (-786547477/10000000000) (786547477/10000000000) pt36.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1609880919/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (998006009/1250000000) := sin_encl2 _ (207/256) (iadd (1609880919/2500000000) (998006009/1250000000) (imul_nn (3595201617/5000000000) (3616584257/5000000000) pt36.2 hd5.1 (by norm_num)) (imul_px (-375439779/5000000000) (375439779/5000000000) pt36.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (6077789337/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (307668411/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1609880919/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (998006009/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (72707277/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1719919371/5000000000) := imul_nn (72707277/400000000) (1719919371/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1925865663/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (357057623/1000000000) := imul_nn (1925865663/10000000000) (357057623/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (9256738389/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14612554639/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-99166593/78125000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-6978444647/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (41412936612246447673/1440000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (3340914706324290847/115200000000000000) := imul_nn (41412936612246447673/1440000000000000000) (3340914706324290847/115200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (3802011/1048576) (4056165/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3837/1024) (127077/1048576) (by norm_num) hx6
  have hc6r : (-8912062509/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373608173/500000000) := cos_encl2 _ (3837/1024) (isub (-8912062509/10000000000) (-373608173/500000000) (imul_py (-128473489/156250000) (-8161922673/10000000000) pt37.1 hd6.1 (by norm_num)) (imul_nx (-689759213/10000000000) (689759213/10000000000) pt37.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-6688010391/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2326645681/5000000000) := sin_encl2 _ (3837/1024) (iadd (-6688010391/10000000000) (-2326645681/5000000000) (imul_py (-5691548869/10000000000) (-1412438221/2500000000) pt37.2 hd6.1 (by norm_num)) (imul_nx (-498230761/5000000000) (498230761/5000000000) pt37.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-8912062509/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-373608173/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-6688010391/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2326645681/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3638335479/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1949093443/10000000000) := imul_px (-3638335479/10000000000) (-1949093443/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1365184853/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-24275967/200000000) := imul_px (-1365184853/5000000000) (-24275967/200000000) hp6 hs6 (by norm_num)
  have hS6 : (561840291/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3165865299/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1542369361/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-8192242997/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (44975821275093861827/1440000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1511810026637582491/48000000000000000) := imul_nn (44975821275093861827/1440000000000000000) (1511810026637582491/48000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (6396801/1048576) (6672511/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (12763/2048) (137855/1048576) (by norm_num) hx7
  have hc7r : (9833211963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10054219689/10000000000) := cos_encl2 _ (12763/2048) (isub (9833211963/10000000000) (10054219689/10000000000) (imul_nn (2475140617/2500000000) (156044831/156250000) pt38.1 hd7.1 (by norm_num)) (imul_nx (-13470101/2000000000) (13470101/2000000000) pt38.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1825254227/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (805095893/10000000000) := sin_encl2 _ (12763/2048) (iadd (-1825254227/10000000000) (805095893/10000000000) (imul_py (-51229279/1000000000) (-63483193/1250000000) pt38.2 hd7.1 (by norm_num)) (imul_px (-1312961437/10000000000) (1312961437/10000000000) pt38.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (9833211963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (10054219689/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1825254227/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (805095893/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (8925481/39062500) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (3800139283/10000000000) := imul_nn (8925481/39062500) (3800139283/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-689881513/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1901861/62500000) := imul_px (-689881513/10000000000) (1901861/62500000) hp7 hs7 (by norm_num)
  have hS7 : (3951663023/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16463600479/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-16113575123/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-7887945237/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-102897503/125000000) (-1975831511/10000000000) hM hS7 (by norm_num)
  have e2 := imul_px (-260810522347/10000000000) (-126606998793/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (62478367/39062500) (26600974981/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (-50609572127/2000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (-101981855323/10000000000) := iadd (-50609572127/2000000000) (-101981855323/10000000000) (iadd (-269042322587/10000000000) (-4018213447/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (126853871459/10000000000) (53295190023/2000000000) hT hS7 (by norm_num)
  have f2 := imul_nx (1971986309/10000000000) (4028393781/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (-4829170591/10000000000) (13313027/62500000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (116666999577/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (269333134397/10000000000) := isub (116666999577/10000000000) (269333134397/10000000000) (isub (118797083897/10000000000) (132251981903/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-950034821/5000000000) (-8925481/156250000) hM hr7 (by norm_num)
  have u2 := imul_px (-11166259281/10000000000) (307830731/625000000) hT hi7 (by norm_num)
  have hY := iadd (-13066328923/10000000000) (272128807/625000000) u1 u2 (by norm_num)
  have v1 := imul_nn (9168650771/2500000000) (3075407859/500000000) hT hr7 (by norm_num)
  have v2 := imul_nx (-1901861/125000000) (344940757/10000000000) hM hi7 (by norm_num)
  have hYI := isub (36329662327/10000000000) (3083015303/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2623539526669/10000000000) (-2577497921489/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (16185763889/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-49849078079/500000000) (-29446923169/500000000) hw hr7 (by norm_num)
  have g2 := imul_px (-5583129641/10000000000) (307830731/1250000000) hwi hi7 (by norm_num)
  have hZ := iadd (-1002564691221/10000000000) (-146618954383/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (3075407859/1000000000) hwi hr7 (by norm_num)
  have g4 := imul_nx (-19958430031/2500000000) (11312071363/625000000) hw hi7 (by norm_num)
  have hZI := isub (-11312071363/625000000) (55293899357/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-53432037007/2000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (-102430545831/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (83682166287/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (31560603081/1250000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (102430545831/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_neg (d := (102430545831/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (83682166287/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (1/2) (3/4) (9323/576) (3170597/8388608) (102430545831/10000000000) (83682166287/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (9323/576) ≤ t) (h4 : t ≤ (3917/240)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9323/576) ≤ t ∧ t ≤ (3917/240) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (359011731352871529/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1357528753128393389/120000000000000000) := imul_nn (359011731352871529/32000000000000000) (1357528753128393389/120000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2587849/524288) (2637111/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (10205/2048) (24631/524288) (by norm_num) hx2
  have hc2r : (1108337299/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (156252511/500000000) := cos_encl2 _ (10205/2048) (isub (1108337299/5000000000) (156252511/500000000) (imul_nn (83418371/312500000) (1336168473/5000000000) pt39.1 hd2.1 (by norm_num)) (imul_nx (-226356637/5000000000) (226356637/5000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-9761863649/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4750068583/5000000000) := sin_encl2 _ (10205/2048) (iadd (-9761863649/10000000000) (-4750068583/5000000000) (imul_py (-1927263503/2000000000) (-96256833/100000000) pt39.2 hd2.1 (by norm_num)) (imul_px (-62773067/5000000000) (62773067/5000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (1108337299/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (156252511/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-9761863649/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4750068583/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (263608459/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (552436181/2500000000) := imul_nn (263608459/2000000000) (552436181/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-6902681611/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2824407021/5000000000) := imul_px (-6902681611/10000000000) (-2824407021/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2263608459/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3052436181/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-6902681611/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2824407021/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (5121181183622050247/288000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (4303264334716469083/240000000000000000) := imul_nn (5121181183622050247/288000000000000000) (4303264334716469083/240000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (5468535/1048576) (5624457/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (10833/2048) (77961/1048576) (by norm_num) hx3
  have hc3r : (4818336687/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6079535767/10000000000) := cos_encl2 _ (10833/2048) (isub (4818336687/10000000000) (6079535767/10000000000) (imul_nn (2720697801/5000000000) (1364119213/2500000000) pt40.1 hd3.1 (by norm_num)) (imul_nx (-124611783/2000000000) (124611783/2000000000) pt40.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-4392916299/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7951298969/10000000000) := sin_encl2 _ (10833/2048) (iadd (-4392916299/5000000000) (-7951298969/10000000000) (imul_py (-8380146799/10000000000) (-130577887/156250000) pt40.2 hd3.1 (by norm_num)) (imul_px (-405685799/10000000000) (405685799/10000000000) pt40.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (4818336687/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6079535767/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-4392916299/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7951298969/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2113761897/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (877505659/2500000000) := imul_nn (2113761897/10000000000) (877505659/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-634063037/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-872041219/2500000000) := imul_px (-634063037/1250000000) (-872041219/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (419743881/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (49124273/31250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-11975185907/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-4568489459/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2154070388118674239/96000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (271505750625504763/12000000000000000) := imul_nn (2154070388118674239/96000000000000000) (271505750625504763/12000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (3762637/1048576) (3959347/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (7541/2048) (98355/1048576) (by norm_num) hx4
  have hc4r : (-1132126553/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8053925339/10000000000) := cos_encl2 _ (7541/2048) (isub (-1132126553/1250000000) (-8053925339/10000000000) (imul_py (-8574328513/10000000000) (-34146437/40000000) pt41.1 hd4.1 (by norm_num)) (imul_nx (-482683911/10000000000) (482683911/10000000000) pt41.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1190043799/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4319060783/10000000000) := sin_encl2 _ (7541/2048) (iadd (-1190043799/2000000000) (-4319060783/10000000000) (imul_py (-5145958663/10000000000) (-1024664223/2000000000) pt41.2 hd4.1 (by norm_num)) (imul_nx (-201065083/2500000000) (201065083/2500000000) pt41.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-1132126553/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8053925339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1190043799/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4319060783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1132126823/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1423745681/5000000000) := imul_px (-1132126823/2500000000) (-1423745681/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2975110207/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-763508957/5000000000) := imul_px (-2975110207/10000000000) (-763508957/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (89032969/100000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6436137999/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-7475148057/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-333249901/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5001596552538138647/192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (630416830300785583/24000000000000000) := imul_nn (5001596552538138647/192000000000000000) (630416830300785583/24000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (240419/262144) (297437/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (2101/2048) (28509/262144) (by norm_num) hx5
  have hc5r : (4222796691/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6113499613/10000000000) := cos_encl2 _ (2101/2048) (isub (4222796691/10000000000) (6113499613/10000000000) (imul_nn (644102697/1250000000) (647934341/1250000000) pt42.1 hd5.1 (by norm_num)) (imul_px (-186004977/2000000000) (186004977/2000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (496088119/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9115420473/10000000000) := sin_encl2 _ (2101/2048) (iadd (496088119/625000000) (9115420473/10000000000) (imul_nn (8501129391/10000000000) (4275850493/5000000000) pt42.2 hd5.1 (by norm_num)) (imul_px (-563719487/10000000000) (563719487/10000000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (4222796691/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (6113499613/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (496088119/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9115420473/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1262910047/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (683510301/2500000000) := imul_nn (1262910047/10000000000) (683510301/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (2373837873/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2038270773/5000000000) := imul_nn (2373837873/10000000000) (2038270773/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (10166206947/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7803158601/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-12576458241/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3293727643/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (16704573531604449083/576000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1403664368193955513/48000000000000000) := imul_nn (16704573531604449083/576000000000000000) (1403664368193955513/48000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (4056147/1048576) (4309933/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (4085/1024) (126893/1048576) (by norm_num) hx6
  have hc6r : (-7524646341/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2830804471/5000000000) := cos_encl2 _ (4085/1024) (isub (-7524646341/10000000000) (-2830804471/5000000000) (imul_py (-3308677329/5000000000) (-10510241/16000000) pt43.1 hd6.1 (by norm_num)) (imul_nx (-907291683/10000000000) (907291683/10000000000) pt43.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-331926821/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3320839883/5000000000) := sin_encl2 _ (4085/1024) (iadd (-331926821/400000000) (-3320839883/5000000000) (imul_py (-749737403/1000000000) (-7442476261/10000000000) pt43.2 hd6.1 (by norm_num)) (imul_nx (-160159299/2000000000) (160159299/2000000000) pt43.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-7524646341/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2830804471/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-331926821/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3320839883/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1535962507/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1476815239/10000000000) := imul_px (-1535962507/5000000000) (-1476815239/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-846928761/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-866232019/5000000000) := imul_px (-846928761/2500000000) (-866232019/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (7094281933/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14129501963/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3192834657/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2079979831/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (18141720319633975417/576000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (635177504487762589/20000000000000000) := imul_nn (18141720319633975417/576000000000000000) (635177504487762589/20000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 5 (83777/1048576) (359615/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (433/2048) (137919/1048576) (by norm_num) hx7
  have hc7r : (2354182987/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5026673891/5000000000) := cos_encl2 _ (433/2048) (isub (2354182987/2500000000) (5026673891/5000000000) (imul_nn (151449261/156250000) (4888663513/5000000000) pt44.1 hd7.1 (by norm_num)) (imul_px (-69005189/2500000000) (69005189/2500000000) pt44.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (79437903/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (846137851/2500000000) := sin_encl2 _ (433/2048) (iadd (79437903/1000000000) (846137851/2500000000) (imul_nn (2080388977/10000000000) (2098541457/10000000000) pt44.2 hd7.1 (by norm_num)) (imul_px (-1286009947/10000000000) (1286009947/10000000000) pt44.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2354182987/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (5026673891/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (79437903/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (846137851/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (273518317/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (3799809733/10000000000) := imul_nn (273518317/1250000000) (3799809733/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (184588213/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (39976271/312500000) := imul_nn (184588213/10000000000) (39976271/312500000) hp7 hs7 (by norm_num)
  have hS7 : (9282428469/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1120581981/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-986224067/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1760169663/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1120581981/1250000000) (-2320607117/10000000000) hM hS7 (by norm_num)
  have e2 := imul_px (-25753597803/1000000000) (-56979381139/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (1914628219/1250000000) (26598668131/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (-125591804063/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (-5605043829/625000000) := iadd (-125591804063/5000000000) (-5605043829/625000000) (iadd (-133250316939/5000000000) (-23255873879/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (75121597757/5000000000) (73155326993/2500000000) hT hS7 (by norm_num)
  have f2 := imul_nx (1760169663/10000000000) (986224067/1250000000) hM hI7 (by norm_num)
  have f3 := icmul (1292117491/10000000000) (279833897/312500000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (66699359137/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (144784510409/5000000000) := isub (66699359137/5000000000) (144784510409/5000000000) (isub (71176701489/5000000000) (290861138309/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1899904867/10000000000) (-273518317/5000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (186731327/625000000) (20878273801/10000000000) hT hi7 (by norm_num)
  have hY := iadd (217559273/2000000000) (20331237167/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (7083364637/2000000000) (62016061351/10000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-39976271/625000000) (-46147053/10000000000) hM hi7 (by norm_num)
  have hYI := isub (17731485119/5000000000) (62655681687/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-533489201389/2000000000) (-655259881667/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (81604166667/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-202715745989/2000000000) (-573521856099/10000000000) hw hr7 (by norm_num)
  have g2 := imul_nn (0) (10439136901/10000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-202715745989/2000000000) (-281541359599/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (7752007669/2500000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-68246108449/2000000000) (-48381300243/10000000000) hw hi7 (by norm_num)
  have hZI := isub (48381300243/10000000000) (372238572921/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-136707820081/5000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (-1938559303/200000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10264684529/1000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (138134473641/5000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1938559303/200000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_neg (d := (1938559303/200000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (10264684529/1000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (1/2) (3/4) (3917/240) (3170597/8388608) (1938559303/200000000) (10264684529/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (23113/1440) ≤ t) (h4 : t ≤ (3917/240)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (23113/1440) ≤ t ∧ t ≤ (3917/240) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp22 rp23 h1 h2
  have hx2r : (890039488014471699/80000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1357528753128393389/120000000000000000) := imul_nn (890039488014471699/80000000000000000) (1357528753128393389/120000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (5077527/1048576) (5274089/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (10109/2048) (98281/1048576) (by norm_num) hx2
  have hc2r : (1294184741/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (782950627/2500000000) := cos_encl2 _ (10109/2048) (isub (1294184741/10000000000) (782950627/2500000000) (imul_nn (1104061333/5000000000) (2217864583/10000000000) pt45.1 hd2.1 (by norm_num)) (imul_nx (-36557517/400000000) (36557517/400000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-4979414381/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-950024563/1000000000) := sin_encl2 _ (10109/2048) (iadd (-4979414381/5000000000) (-950024563/1000000000) (imul_py (-1950190521/2000000000) (-9708121787/10000000000) pt45.2 hd2.1 (by norm_num)) (imul_px (-207876157/10000000000) (207876157/10000000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (1294184741/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (782950627/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-4979414381/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-950024563/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (80886527/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (931090707/5000000000) := imul_nn (80886527/1250000000) (931090707/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-5921556603/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2375060841/5000000000) := imul_px (-5921556603/10000000000) (-2375060841/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1330886527/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5931090707/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5921556603/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2375060841/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp25 rp26 h1 h2
  have hx3r : (12696112913982242557/720000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (4303264334716469083/240000000000000000) := imul_nn (12696112913982242557/720000000000000000) (4303264334716469083/240000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (5312887/1048576) (5624457/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (10681/2048) (155785/1048576) (by norm_num) hx3
  have hc3r : (3465160577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3060884297/5000000000) := cos_encl2 _ (10681/2048) (isub (3465160577/10000000000) (3060884297/5000000000) (imul_nn (4766866883/10000000000) (301253893/625000000) pt46.1 hd3.1 (by norm_num)) (imul_nx (-650853153/5000000000) (650853153/5000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-189555713/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7948874089/10000000000) := sin_encl2 _ (10681/2048) (iadd (-189555713/200000000) (-7948874089/10000000000) (imul_py (-1095209737/1250000000) (-8664981843/10000000000) pt46.2 hd3.1 (by norm_num)) (imul_px (-358053877/5000000000) (358053877/5000000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (3465160577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3060884297/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-189555713/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7948874089/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1155053043/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (671391957/2500000000) := imul_nn (1155053043/10000000000) (671391957/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-2078911987/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-264962359/1000000000) := imul_px (-2078911987/5000000000) (-264962359/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (11802145259/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7273874621/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-10079380577/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-924968159/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4r : (5340236928090412709/240000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (271505750625504763/12000000000000000) := imul_nn (5340236928090412709/240000000000000000) (271505750625504763/12000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (3566657/1048576) (3959743/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3675/1024) (196543/1048576) (by norm_num) hx4
  have hc4r : (-9826980141/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8047219929/10000000000) := cos_encl2 _ (3675/1024) (isub (-9826980141/10000000000) (-8047219929/10000000000) (imul_py (-2254073101/2500000000) (-4428953833/5000000000) pt47.1 hd4.1 (by norm_num)) (imul_nx (-810687737/10000000000) (810687737/10000000000) pt47.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-3007546877/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-255912507/1000000000) := sin_encl2 _ (3675/1024) (iadd (-3007546877/5000000000) (-255912507/1000000000) (imul_py (-4325097837/10000000000) (-4249120987/10000000000) pt47.2 hd4.1 (by norm_num)) (imul_nx (-1689995917/10000000000) (1689995917/10000000000) pt47.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-9826980141/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8047219929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-3007546877/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-255912507/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1737181777/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1005902011/5000000000) := imul_px (-1737181777/5000000000) (-1005902011/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-531664413/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-319890481/5000000000) := imul_px (-531664413/2500000000) (-319890481/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1665556341/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (626797261/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-12206038229/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4019763117/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp31 rp32 h1 h2
  have hx5r : (12399646156689262957/480000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (630416830300785583/24000000000000000) := imul_nn (12399646156689262957/480000000000000000) (630416830300785583/24000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (91731/131072) (148781/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (1879/2048) (28525/131072) (by norm_num) hx5
  have hc5r : (1051540099/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7806356117/10000000000) := cos_encl2 _ (1879/2048) (isub (1051540099/2500000000) (7806356117/10000000000) (imul_nn (1186857753/2000000000) (1519556937/2500000000) pt48.1 hd5.1 (by norm_num)) (imul_px (-1728128369/10000000000) (1728128369/10000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (64298867/100000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2315880649/2500000000) := sin_encl2 _ (1879/2048) (iadd (64298867/100000000) (2315880649/2500000000) (imul_nn (96908527/125000000) (248147723/312500000) pt48.2 hd5.1 (by norm_num)) (imul_px (-66139773/500000000) (66139773/500000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1051540099/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (7806356117/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (64298867/100000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2315880649/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (841231527/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2334645999/10000000000) := imul_nn (841231527/10000000000) (2334645999/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (80373531/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (554088121/2000000000) := imul_nn (80373531/625000000) (554088121/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (573063327/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14870591219/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-10920061733/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5269085629/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-743529561/2000000000) (0) hM hS5 (by norm_num)
  have e2 := imul_px (-35644901507/2000000000) (-10571560429/1250000000) hT hI5 (by norm_num)
  have e3 := icmul (841231527/2000000000) (2334645999/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (-35547199541/2000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (-72899253437/10000000000) := iadd (-35547199541/2000000000) (-72899253437/10000000000) (iadd (-9097107767/500000000) (-10571560429/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (147169029743/10000000000) (121350220427/5000000000) hT hS5 (by norm_num)
  have f2 := imul_nx (0) (1365007717/5000000000) hM hI5 (by norm_num)
  have f3 := icmul (80373531/125000000) (554088121/400000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (32646702821/2500000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (118135279187/5000000000) := isub (32646702821/2500000000) (118135279187/5000000000) (isub (144439014309/10000000000) (121350220427/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1167323/20000000) (0) hM hr5 (by norm_num)
  have u2 := imul_nn (103204079/50000000) (72345439/16000000) hT hi5 (by norm_num)
  have hY := iadd (200571543/100000000) (72345439/16000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3375587549/2500000000) (38103368243/10000000000) hT hr5 (by norm_num)
  have v2 := imul_py (-86576269/1250000000) (0) hM hi5 (by norm_num)
  have hYI := isub (3375587549/2500000000) (7759195679/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-533239201389/2000000000) (-2576247921489/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (40126736111/5000000000) (81604166667/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-622462384017/10000000000) (-54180524323/2500000000) hw hr5 (by norm_num)
  have g2 := imul_nn (10320407899/10000000000) (72345439/16000000) hwi hi5 (by norm_num)
  have hZ := iadd (-306070988059/5000000000) (-171506197917/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3375587549/5000000000) (38103368243/10000000000) hwi hr5 (by norm_num)
  have g4 := imul_py (-738653767853/10000000000) (-33129942749/1000000000) hw hi5 (by norm_num)
  have hZI := isub (84512650647/2500000000) (24273660503/312500000) g3 g4 (by norm_num)
  have hPR2 : (-105273156831/5000000000) ≤ PRe2 5 σ t ∧ PRe2 5 σ t ≤ (-42893133609/5000000000) := PRe2_encl 5 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (23364599759/2000000000) ≤ PIm2 5 σ t ∧ PIm2 5 σ t ≤ (48493067109/2000000000) := PIm2_encl 5 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (42893133609/5000000000)^2 ≤ PRe2 5 σ t ^ 2 := sq_lo_neg (d := (42893133609/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (23364599759/2000000000)^2 ≤ PIm2 5 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 5 σ t (3/4) (1) (3917/240) (627195/2097152) (42893133609/5000000000) (23364599759/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3917/240) ≤ t) (h4 : t ≤ (47393/2880)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3917/240) ≤ t ∧ t ≤ (47393/2880) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (452509584374942973/40000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (16425162164159802881/1440000000000000000) := imul_nn (452509584374942973/40000000000000000) (16425162164159802881/1440000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (5273461/1048576) (5372043/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2599/512) (49291/1048576) (by norm_num) hx2
  have hc2r : (778719283/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (159897349/400000000) := cos_encl2 _ (2599/512) (isub (778719283/2500000000) (159897349/400000000) (imul_nn (3554189823/10000000000) (1779060517/5000000000) pt49.1 hd2.1 (by norm_num)) (imul_nx (-439312691/10000000000) (439312691/10000000000) pt49.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2378208433/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7162493/7812500) := sin_encl2 _ (2599/512) (iadd (-2378208433/2500000000) (-7162493/7812500) (imul_py (-9345575141/10000000000) (-9335249631/10000000000) pt49.2 hd2.1 (by norm_num)) (imul_px (-167258591/10000000000) (167258591/10000000000) pt49.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (778719283/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (159897349/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2378208433/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7162493/7812500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (1852116593/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2826613161/10000000000) := imul_nn (1852116593/10000000000) (2826613161/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-6726590827/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-272565941/500000000) := imul_px (-6726590827/10000000000) (-272565941/500000000) hp2 hs2 (by norm_num)
  have hS2 : (11852116593/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (12826613161/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-6726590827/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-272565941/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (2151632167354668113/120000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (52066532196889869607/2880000000000000000) := imul_nn (2151632167354668113/120000000000000000) (52066532196889869607/2880000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2812117/524288) (2890027/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (11137/2048) (38955/524288) (by norm_num) hx3
  have hc3r : (6061676659/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (359584221/500000000) := cos_encl2 _ (11137/2048) (isub (6061676659/10000000000) (359584221/500000000) (imul_nn (6617522079/10000000000) (6635839/10000000) pt50.1 hd3.1 (by norm_num)) (imul_nx (-27792271/500000000) (27792271/500000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-7974066621/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6967320907/10000000000) := sin_encl2 _ (11137/2048) (iadd (-7974066621/10000000000) (-6967320907/10000000000) (imul_py (-74810187/100000000) (-1865092207/2500000000) pt50.2 hd3.1 (by norm_num)) (imul_px (-493047921/10000000000) (493047921/10000000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (6061676659/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (359584221/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-7974066621/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6967320907/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (13296021/50000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1038030537/2500000000) := imul_nn (13296021/50000000) (1038030537/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-2301915427/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-3056502361/10000000000) := imul_px (-2301915427/5000000000) (-3056502361/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (14511320793/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16978735309/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-11330421681/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-8507821181/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (905019168750493081/40000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3285032432829856327/144000000000000000) := imul_nn (905019168750493081/40000000000000000) (3285032432829856327/144000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (989835/262144) (1038965/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (7925/2048) (24565/262144) (by norm_num) hx4
  have hc4r : (-808836327/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1702128061/2500000000) := cos_encl2 _ (7925/2048) (isub (-808836327/1000000000) (-1702128061/2500000000) (imul_py (-3732412641/5000000000) (-929006279/1250000000) pt51.1 hd4.1 (by norm_num)) (imul_nx (-155884497/2500000000) (155884497/2500000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-7353564293/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5925320763/10000000000) := sin_encl2 _ (7925/2048) (iadd (-7353564293/10000000000) (-5925320763/10000000000) (imul_py (-6654050159/10000000000) (-6624834897/10000000000) pt51.2 hd4.1 (by norm_num)) (imul_nx (-349757067/5000000000) (349757067/5000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-808836327/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1702128061/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-7353564293/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-5925320763/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-20220913/50000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-2407171533/10000000000) := imul_px (-20220913/50000000) (-2407171533/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-229798939/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2094916327/10000000000) := imul_px (-229798939/625000000) (-2094916327/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (10467138193/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (56920171/39062500) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3001440941/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2650684377/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (2101389434333571713/80000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (7627609098403148107/288000000000000000) := imul_nn (2101389434333571713/80000000000000000) (7627609098403148107/288000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (594705/524288) (708847/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1273/1024) (57071/524288) (by norm_num) hx5
  have hc5r : (2168315849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (531082681/1250000000) := cos_encl2 _ (1273/1024) (isub (2168315849/10000000000) (531082681/1250000000) (imul_nn (3198955857/10000000000) (10056317/31250000) pt52.1 hd5.1 (by norm_num)) (imul_px (-128830001/1250000000) (128830001/1250000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1132709893/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1963672969/2000000000) := sin_encl2 _ (1273/1024) (iadd (1132709893/1250000000) (1963672969/2000000000) (imul_nn (2352993649/2500000000) (9468069393/10000000000) pt52.2 hd5.1 (by norm_num)) (imul_px (-87573863/2500000000) (87573863/2500000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (2168315849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (531082681/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1132709893/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1963672969/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (648477317/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (19000599/100000000) := imul_nn (648477317/10000000000) (19000599/100000000) hp5 hc5 (by norm_num)
  have hi5 : (1355036303/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1097726987/2500000000) := imul_nn (1355036303/5000000000) (1097726987/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (1111561551/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4117905919/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-12297132099/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-155295739/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (7018321840962632957/240000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (16983371305033478077/576000000000000000) := imul_nn (7018321840962632957/240000000000000000) (16983371305033478077/576000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (4309923/1048576) (4564061/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (4333/1024) (127069/1048576) (by norm_num) hx6
  have hc6r : (-285025677/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3517838423/10000000000) := cos_encl2 _ (4333/1024) (isub (-285025677/500000000) (-3517838423/10000000000) (imul_py (-925231997/2000000000) (-2296095989/5000000000) pt53.1 hd6.1 (by norm_num)) (imul_nx (-214870711/2000000000) (214870711/2000000000) pt53.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9426196981/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-411994093/500000000) := sin_encl2 _ (4333/1024) (iadd (-9426196981/10000000000) (-411994093/500000000) (imul_py (-4432793809/5000000000) (-8800491223/10000000000) pt53.2 hd6.1 (by norm_num)) (imul_nx (-560609363/10000000000) (560609363/10000000000) pt53.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-285025677/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3517838423/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9426196981/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-411994093/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-290903209/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-18352371/200000000) := imul_px (-290903209/1250000000) (-18352371/200000000) hp6 hc6 (by norm_num)
  have hi6 : (-3848230067/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-537337673/2500000000) := imul_px (-3848230067/10000000000) (-537337673/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (4394194919/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7777002563/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-8072681083/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2090295063/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-7777002563/10000000000) (-2197097459/10000000000) hM hS6 (by norm_num)
  have e2 := imul_px (-66421627529/2500000000) (-68230714681/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (-872709627/625000000) (-55057113/100000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (-287426866711/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (-144164238121/10000000000) := iadd (-287426866711/10000000000) (-144164238121/10000000000) (iadd (-273463512679/10000000000) (-138658526821/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (71716922907/5000000000) (255955196159/10000000000) hT hS6 (by norm_num)
  have f2 := imul_nx (2090295063/10000000000) (8072681083/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (-11544690201/5000000000) (-1612013019/1250000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (148257268883/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (138477140749/5000000000) := isub (148257268883/10000000000) (138477140749/5000000000) (isub (135361164731/10000000000) (31733112637/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (229404637/10000000000) (290903209/2500000000) hM hr6 (by norm_num)
  have u2 := imul_px (-1266521997/200000000) (-35079194419/10000000000) hT hi6 (by norm_num)
  have hY := iadd (-63096695213/10000000000) (-33915581583/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-38296599401/10000000000) (-7488149709/5000000000) hT hr6 (by norm_num)
  have v2 := imul_nx (537337673/10000000000) (962057517/5000000000) hM hi6 (by norm_num)
  have hYI := isub (-8044142887/2000000000) (-15513637091/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2711717362317/10000000000) (-83279562717/312500000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (82279513889/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (15283774317/625000000) (3944236413/62500000) hw hr6 (by norm_num)
  have g2 := imul_px (-1266521997/400000000) (0) hwi hi6 (by norm_num)
  have hZ := iadd (212877339147/10000000000) (3944236413/62500000) g1 g2 (by norm_num)
  have g3 := imul_px (-19148299701/10000000000) (0) hwi hr6 (by norm_num)
  have g4 := imul_nx (35799397151/625000000) (65220701793/625000000) hw hi6 (by norm_num)
  have hZI := isub (-1062679528389/10000000000) (-35799397151/625000000) g3 g4 (by norm_num)
  have hPR2 : (-26751244621/1000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (-103850920707/10000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (141254649533/10000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (289109217127/10000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (103850920707/10000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_neg (d := (103850920707/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (141254649533/10000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (1/2) (3/4) (47393/2880) (856159/2097152) (103850920707/10000000000) (141254649533/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (47393/2880) ≤ t) (h4 : t ≤ (23891/1440)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (47393/2880) ≤ t ∧ t ≤ (23891/1440) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1825018018235186139/160000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (8279989645389442547/720000000000000000) := imul_nn (1825018018235186139/160000000000000000) (8279989645389442547/720000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (5371899/1048576) (5470213/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2647/512) (49157/1048576) (by norm_num) hx2
  have hc2r : (199596373/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (4837940537/10000000000) := cos_encl2 _ (2647/512) (isub (199596373/500000000) (4837940537/10000000000) (imul_nn (176500279/400000000) (2208680511/5000000000) pt54.1 hd2.1 (by norm_num)) (imul_nx (-84115903/2000000000) (84115903/2000000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-367141409/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2188626791/2500000000) := sin_encl2 _ (2647/512) (iadd (-367141409/400000000) (-2188626791/2500000000) (imul_py (-8971450363/10000000000) (-4480796013/5000000000) pt54.2 hd2.1 (by norm_num)) (imul_px (-103542431/5000000000) (103542431/5000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (199596373/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4837940537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-367141409/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2188626791/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (2373613717/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (427617671/1250000000) := imul_nn (2373613717/10000000000) (427617671/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-649020603/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2602729947/5000000000) := imul_px (-649020603/1000000000) (-2602729947/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (12373613717/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1677617671/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-649020603/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2602729947/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (26033266098401783477/1440000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (26246946188591055109/1440000000000000000) := imul_nn (26033266098401783477/1440000000000000000) (26246946188591055109/1440000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1444983/262144) (1483913/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (11441/2048) (19465/262144) (by norm_num) hx3
  have hc3r : (1792901607/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4072883021/5000000000) := cos_encl2 _ (11441/2048) (isub (1792901607/2500000000) (4072883021/5000000000) (imul_nn (7648115083/10000000000) (7669257387/10000000000) pt55.1 hd3.1 (by norm_num)) (imul_nx (-95301731/2000000000) (95301731/2000000000) pt55.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-349341229/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-291510073/500000000) := sin_encl2 _ (11441/2048) (iadd (-349341229/500000000) (-291510073/500000000) (imul_py (-320867929/500000000) (-319983373/500000000) pt55.2 hd3.1 (by norm_num)) (imul_px (-284733/5000000) (284733/5000000) pt55.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1792901607/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4072883021/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-349341229/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-291510073/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (3146120621/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (470296159/1000000000) := imul_nn (3146120621/10000000000) (470296159/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (-4033846229/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2557658067/10000000000) := imul_px (-4033846229/10000000000) (-2557658067/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (7759867169/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9061951479/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-10524052259/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-7763117961/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (10950108109418462749/480000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1655997929076827749/72000000000000000) := imul_nn (10950108109418462749/480000000000000000) (1655997929076827749/72000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (4155361/1048576) (4352031/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (2077/512) (98335/1048576) (by norm_num) hx4
  have hc4r : (-3420407357/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5327423703/10000000000) := cos_encl2 _ (2077/512) (isub (-3420407357/5000000000) (-5327423703/10000000000) (imul_py (-762190693/1250000000) (-6070712873/10000000000) pt56.1 hd4.1 (by norm_num)) (imul_nx (-74328917/1000000000) (74328917/1000000000) pt56.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1062217709/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7319242429/10000000000) := sin_encl2 _ (2077/512) (iadd (-1062217709/1250000000) (-7319242429/10000000000) (imul_py (-1585183677/2000000000) (-1972766429/2500000000) pt56.2 hd4.1 (by norm_num)) (imul_nx (-571823287/10000000000) (571823287/10000000000) pt56.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-3420407357/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-5327423703/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1062217709/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-7319242429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-3420408173/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1883527887/10000000000) := imul_px (-3420408173/10000000000) (-1883527887/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-84977437/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1293870921/5000000000) := imul_px (-84977437/200000000) (-1293870921/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2419865233/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16240375071/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-14772924109/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-10350859803/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (25425363661315027877/960000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (3845108116598434609/144000000000000000) := imul_nn (25425363661315027877/960000000000000000) (3845108116598434609/144000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (1417685/1048576) (1646123/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (187/128) (114219/1048576) (by norm_num) hx5
  have hc5r : (1791183/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (544772613/2500000000) := cos_encl2 _ (187/128) (isub (1791183/2500000000) (544772613/2500000000) (imul_nn (544937693/5000000000) (548189899/5000000000) pt57.1 hd5.1 (by norm_num)) (imul_px (-541355327/5000000000) (541355327/5000000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (2440330273/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10059142019/10000000000) := sin_encl2 _ (187/128) (iadd (2440330273/2500000000) (10059142019/10000000000) (imul_nn (2470186813/2500000000) (9939715859/10000000000) pt57.2 hd5.1 (by norm_num)) (imul_px (-1492827/125000000) (1492827/125000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (1791183/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (544772613/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (2440330273/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (10059142019/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (2142753/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (487259627/5000000000) := imul_nn (2142753/10000000000) (487259627/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (364914279/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (899717363/2000000000) := imul_nn (364914279/1250000000) (899717363/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (6050734459/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (688595773/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-11853609877/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1463068247/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (84916856525080945553/2880000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (8561385095869744999/288000000000000000) := imul_nn (84916856525080945553/2880000000000000000) (8561385095869744999/288000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (4563395/1048576) (4817469/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (9161/2048) (127037/1048576) (by norm_num) hx6
  have hc6r : (-3546698531/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-587641929/5000000000) := cos_encl2 _ (9161/2048) (isub (-3546698531/10000000000) (-587641929/5000000000) (imul_py (-473937327/2000000000) (-1176147877/5000000000) pt58.1 hd6.1 (by norm_num)) (imul_nx (-147126487/1250000000) (147126487/1250000000) pt58.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-10002265037/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1169597777/1250000000) := sin_encl2 _ (9161/2048) (iadd (-10002265037/10000000000) (-1169597777/1250000000) (imul_py (-9715172941/10000000000) (-1205484289/1250000000) pt58.2 hd6.1 (by norm_num)) (imul_nx (-2242907/78125000) (2242907/78125000) pt58.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-3546698531/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-587641929/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-10002265037/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1169597777/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-180991761/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-153284793/5000000000) := imul_px (-180991761/1250000000) (-153284793/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-255213059/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2440691101/10000000000) := imul_px (-255213059/625000000) (-2440691101/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1065353483/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16908324739/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-15937018821/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-8292964089/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-845416237/1000000000) (-2663383707/10000000000) hM hS6 (by norm_num)
  have e2 := imul_px (-52882127313/2000000000) (-34117052697/2500000000) hT hI6 (by norm_num)
  have e3 := icmul (-542975283/625000000) (-459854379/2500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (-281552403463/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (-140971012011/10000000000) := iadd (-281552403463/10000000000) (-140971012011/10000000000) (iadd (-54572959787/2000000000) (-27826318899/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (87656766701/5000000000) (28052554607/1000000000) hT hS6 (by norm_num)
  have f2 := imul_nx (1036620511/5000000000) (7968509411/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (-765639177/312500000) (-7322073303/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (181989170597/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (37869094839/1250000000) := isub (181989170597/10000000000) (37869094839/1250000000) (isub (167345023991/10000000000) (34806538131/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (19160599/2500000000) (180991761/2500000000) hM hr6 (by norm_num)
  have u2 := imul_px (-33873862181/5000000000) (-10040943867/2500000000) hT hi6 (by norm_num)
  have hY := iadd (-33835540983/5000000000) (-4929976053/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-12011317117/5000000000) (-5044879301/10000000000) hT hr6 (by norm_num)
  have v2 := imul_nx (24406911/400000000) (255213059/1250000000) hM hi6 (by norm_num)
  have hYI := isub (-13032169353/5000000000) (-1413763019/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1378176796393/5000000000) (-677304340579/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (10369357639/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (41528182257/5000000000) (199550916279/5000000000) hw hr6 (by norm_num)
  have g2 := imul_px (-16936931091/5000000000) (0) hwi hi6 (by norm_num)
  have hZ := iadd (12295625583/2500000000) (199550916279/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-12011317117/10000000000) (0) hwi hr6 (by norm_num)
  have g4 := imul_nx (661236270687/10000000000) (1125531891361/10000000000) hw hi6 (by norm_num)
  have hZI := isub (-568771604239/5000000000) (-661236270687/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-261149408941/10000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (-5079619501/500000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (84508742703/5000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (306801090973/10000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5079619501/500000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_neg (d := (5079619501/500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (84508742703/5000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (1/2) (3/4) (23891/1440) (856159/2097152) (5079619501/500000000) (84508742703/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (3917/240) ≤ t) (h4 : t ≤ (23891/1440)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3917/240) ≤ t ∧ t ≤ (23891/1440) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp22 rp23 h1 h2
  have hx2r : (452509584374942973/40000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (8279989645389442547/720000000000000000) := imul_nn (452509584374942973/40000000000000000) (8279989645389442547/720000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (5273595/1048576) (5470213/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2623/512) (98309/1048576) (by norm_num) hx2
  have hc2r : (622996469/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (2425862279/5000000000) := cos_encl2 _ (2623/512) (isub (622996469/2000000000) (2425862279/5000000000) (imul_nn (3974580797/10000000000) (1996063053/5000000000) pt59.1 hd2.1 (by norm_num)) (imul_nx (-214899613/2500000000) (214899613/2500000000) pt59.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-4771432337/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2188501807/2500000000) := sin_encl2 _ (2623/512) (iadd (-4771432337/5000000000) (-2188501807/2500000000) (imul_py (-1833716763/2000000000) (-9128288087/10000000000) pt59.2 hd2.1 (by norm_num)) (imul_px (-374280859/10000000000) (374280859/10000000000) pt59.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (622996469/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2425862279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-4771432337/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2188501807/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (1557490801/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1442426729/5000000000) := imul_nn (1557490801/10000000000) (1442426729/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-567422281/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-437700257/1000000000) := imul_px (-567422281/1000000000) (-437700257/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (11557490801/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6442426729/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-567422281/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-437700257/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp25 rp26 h1 h2
  have hx3r : (2151632167354668113/120000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (26246946188591055109/1440000000000000000) := imul_nn (2151632167354668113/120000000000000000) (26246946188591055109/1440000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1406071/262144) (1483913/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (11289/2048) (38921/262144) (by norm_num) hx3
  have hc3r : (3029316773/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (256465629/312500000) := cos_encl2 _ (11289/2048) (isub (3029316773/5000000000) (256465629/312500000) (imul_nn (1418648107/2000000000) (7172293139/10000000000) pt60.1 hd3.1 (by norm_num)) (imul_nx (-1034606989/10000000000) (1034606989/10000000000) pt60.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-4016627853/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5826683699/10000000000) := sin_encl2 _ (11289/2048) (iadd (-4016627853/5000000000) (-5826683699/10000000000) (imul_py (-3484186101/5000000000) (-6891567203/10000000000) pt60.2 hd3.1 (by norm_num)) (imul_px (-66555219/625000000) (66555219/625000000) pt60.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (3029316773/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (256465629/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-4016627853/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-5826683699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (252442959/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1800148651/5000000000) := imul_nn (252442959/1250000000) (1800148651/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-3524120971/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1942227089/10000000000) := imul_px (-3524120971/10000000000) (-1942227089/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (13577034473/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (412128769/250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-9198343781/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-6319229659/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4r : (905019168750493081/40000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1655997929076827749/72000000000000000) := imul_nn (905019168750493081/40000000000000000) (1655997929076827749/72000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (989835/262144) (1088117/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (8117/2048) (49141/262144) (by norm_num) hx4
  have hc4r : (-511375933/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2658314437/5000000000) := cos_encl2 _ (8117/2048) (isub (-511375933/625000000) (-2658314437/5000000000) (imul_py (-1361828217/2000000000) (-6689502717/10000000000) pt61.1 hd4.1 (by norm_num)) (imul_nx (-1372873843/10000000000) (1372873843/10000000000) pt61.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2150015263/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-591852647/1000000000) := sin_encl2 _ (8117/2048) (iadd (-2150015263/2500000000) (-591852647/1000000000) (imul_py (-7323632821/10000000000) (-7194954701/10000000000) pt61.2 hd4.1 (by norm_num)) (imul_nx (-1276428231/10000000000) (1276428231/10000000000) pt61.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-511375933/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2658314437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2150015263/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-591852647/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-289278029/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-166144573/1250000000) := imul_px (-289278029/1000000000) (-166144573/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-1520290987/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1479630911/10000000000) := imul_px (-1520290987/5000000000) (-1479630911/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (10684254183/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (236812409/156250000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2447785151/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-779886057/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp31 rp32 h1 h2
  have hx5r : (2101389434333571713/80000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (3845108116598434609/144000000000000000) := imul_nn (2101389434333571713/80000000000000000) (3845108116598434609/144000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (1189739/1048576) (1645717/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2769/2048) (227989/1048576) (by norm_num) hx5
  have hc5r : (-925611/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4292512909/10000000000) := cos_encl2 _ (2769/2048) (isub (-925611/2500000000) (4292512909/10000000000) (imul_nn (2118758137/10000000000) (271256541/1250000000) pt62.1 hd5.1 (by norm_num)) (imul_px (-2122460581/10000000000) (2122460581/10000000000) pt62.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (4529567749/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (409341317/400000000) := sin_encl2 _ (2769/2048) (iadd (4529567749/5000000000) (409341317/400000000) (imul_nn (9530964017/10000000000) (4880852203/5000000000) pt62.2 hd5.1 (by norm_num)) (imul_px (-471828519/10000000000) (471828519/10000000000) pt62.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-925611/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4292512909/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (4529567749/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (409341317/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-110729/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1283761327/10000000000) := imul_px (-110729/1000000000) (1283761327/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1811825911/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3060541479/10000000000) := imul_nn (1811825911/10000000000) (3060541479/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (10683146893/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16439755503/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-2606774961/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-4738319091/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-1027484719/2500000000) (0) hM hS5 (by norm_num)
  have e2 := imul_px (-172995723871/10000000000) (-19333329041/2500000000) hT hI5 (by norm_num)
  have e3 := icmul (-110729/200000000) (1283761327/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (-177111199197/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (-70914509529/10000000000) := iadd (-177111199197/10000000000) (-70914509529/10000000000) (iadd (-177105662747/10000000000) (-19333329041/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (43589464979/2500000000) (272751526891/10000000000) hT hS5 (by norm_num)
  have f2 := imul_nx (0) (2606774961/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (1811825911/2000000000) (3060541479/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (3911209439/250000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (32961549667/1250000000) := isub (3911209439/250000000) (32961549667/1250000000) (isub (34350216991/2000000000) (272751526891/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-80235083/2500000000) (276823/10000000000) hM hr5 (by norm_num)
  have u2 := imul_nn (14785254361/5000000000) (6347169833/1250000000) hT hi5 (by norm_num)
  have hY := iadd (2924956839/1000000000) (50777635487/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-9185509/5000000000) (21298848517/10000000000) hT hr5 (by norm_num)
  have v2 := imul_py (-76513537/1000000000) (0) hM hi5 (by norm_num)
  have hYI := isub (-9185509/5000000000) (22063983887/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1377551796393/5000000000) (-83240500217/312500000) hm hsq (by norm_num)
  have hwi := imul_nn (40802083333/5000000000) (165909722223/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-35368954443/1000000000) (152534933/5000000000) hw hr5 (by norm_num)
  have g2 := imul_nn (14785254361/10000000000) (6347169833/1250000000) hwi hi5 (by norm_num)
  have hZ := iadd (-338904290069/10000000000) (5108242853/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-9185509/5000000000) (21298848517/10000000000) hwi hr5 (by norm_num)
  have g4 := imul_py (-843210882467/10000000000) (-12065383611/250000000) hw hi5 (by norm_num)
  have hZI := isub (241298486711/5000000000) (108063716373/1250000000) g3 g4 (by norm_num)
  have hPR2 : (-13009276361/625000000) ≤ PRe2 5 σ t ∧ PRe2 5 σ t ≤ (-16937583983/2000000000) := PRe2_encl 5 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (76729834253/5000000000) ≤ PIm2 5 σ t ∧ PIm2 5 σ t ≤ (139055039181/5000000000) := PIm2_encl 5 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (16937583983/2000000000)^2 ≤ PRe2 5 σ t ^ 2 := sq_lo_neg (d := (16937583983/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (76729834253/5000000000)^2 ≤ PIm2 5 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 5 σ t (3/4) (1) (23891/1440) (627195/2097152) (16937583983/2000000000) (76729834253/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

end RB2_H1_c8
end EM

#print axioms EM.RB2_H1_c8.tile0
#print axioms EM.RB2_H1_c8.tile1
#print axioms EM.RB2_H1_c8.tile2
#print axioms EM.RB2_H1_c8.tile3
#print axioms EM.RB2_H1_c8.tile4
#print axioms EM.RB2_H1_c8.tile5
#print axioms EM.RB2_H1_c8.tile6
#print axioms EM.RB2_H1_c8.tile7
