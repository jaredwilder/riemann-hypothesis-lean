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
namespace RB2_H1_c9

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

theorem pt0 : ((563121161/1000000000) ≤ Real.cos (2719/512) ∧ Real.cos (2719/512) ≤ (5631211611/10000000000)) ∧ ((-165274869/200000000) ≤ Real.sin (2719/512) ∧ Real.sin (2719/512) ≤ (-8263743449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 3 4 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 2 4 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((139016011/156250000) ≤ Real.cos (11897/2048) ∧ Real.cos (11897/2048) ≤ (1779404941/2000000000)) ∧ ((-4565408133/10000000000) ≤ Real.sin (11897/2048) ∧ Real.sin (11897/2048) ≤ (-1141352033/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 3 4 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 2 4 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-3658056989/10000000000) ≤ Real.cos (2221/512) ∧ Real.cos (2221/512) ≤ (-914514247/2500000000)) ∧ ((-1861382487/2000000000) ≤ Real.sin (2221/512) ∧ Real.sin (2221/512) ≤ (-4653456217/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 3 4 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 2 4 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-428306267/2000000000) ≤ Real.cos (3659/2048) ∧ Real.cos (3659/2048) ≤ (-1070765667/5000000000)) ∧ ((9768001/10000000) ≤ Real.sin (3659/2048) ∧ Real.sin (3659/2048) ≤ (9768001001/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 3 4 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 2 4 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1237189917/10000000000) ≤ Real.cos (9905/2048) ∧ Real.cos (9905/2048) ≤ (618594959/5000000000)) ∧ ((-1240396617/1250000000) ≤ Real.sin (9905/2048) ∧ Real.sin (9905/2048) ≤ (-1984634587/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 3 4 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 2 4 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((4254405841/10000000000) ≤ Real.cos (2317/2048) ∧ Real.cos (2317/2048) ≤ (2127202921/5000000000)) ∧ ((4524931793/5000000000) ≤ Real.sin (2317/2048) ∧ Real.sin (2317/2048) ≤ (9049863587/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 3 4 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 2 4 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp18 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp19 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 4 4 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 3 4 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 4 4 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 3 4 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((3534725767/5000000000) ≤ Real.cos (11259/2048) ∧ Real.cos (11259/2048) ≤ (1413890307/2000000000)) ∧ ((-176817093/250000000) ≤ Real.sin (11259/2048) ∧ Real.sin (11259/2048) ≤ (-7072683719/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 2 2 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 1 2 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((1968672267/2000000000) ≤ Real.cos (12505/2048) ∧ Real.cos (12505/2048) ≤ (1230420167/1250000000)) ∧ ((-88150973/500000000) ≤ Real.sin (12505/2048) ∧ Real.sin (12505/2048) ≤ (-1763019459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 2 2 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 1 2 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4749179/10000000000) ≤ Real.cos (4825/1024) ∧ Real.cos (4825/1024) ≤ (-2374589/5000000000)) ∧ ((-9999998873/10000000000) ≤ Real.sin (4825/1024) ∧ Real.sin (4825/1024) ≤ (-1249999859/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 2 2 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 1 2 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-6058893987/10000000000) ≤ Real.cos (2275/1024) ∧ Real.cos (2275/1024) ≤ (-3029446993/5000000000)) ∧ ((7955488901/10000000000) ≤ Real.sin (2275/1024) ∧ Real.sin (2275/1024) ≤ (3977744451/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 2 2 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 1 2 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((89244413/156250000) ≤ Real.cos (681/128) ∧ Real.cos (681/128) ≤ (5711642433/10000000000)) ∧ ((-410417899/500000000) ≤ Real.sin (681/128) ∧ Real.sin (681/128) ≤ (-8208357979/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 2 2 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 1 2 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-215806669/2500000000) ≤ Real.cos (1697/1024) ∧ Real.cos (1697/1024) ≤ (-34529067/400000000)) ∧ ((9962672317/10000000000) ≤ Real.sin (1697/1024) ∧ Real.sin (1697/1024) ≤ (4981336159/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 7 (by norm_num) (1) 2 2 (2396743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 1 2 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((8263919033/10000000000) ≤ Real.cos (11643/2048) ∧ Real.cos (11643/2048) ≤ (4131959517/5000000000)) ∧ ((-1126190787/2000000000) ≤ Real.sin (11643/2048) ∧ Real.sin (11643/2048) ≤ (-2815476967/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((9928508653/10000000000) ≤ Real.cos (13113/2048) ∧ Real.cos (13113/2048) ≤ (4964254327/5000000000)) ∧ ((298403661/2500000000) ≤ Real.sin (13113/2048) ∧ Real.sin (13113/2048) ≤ (238722929/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((3653760951/10000000000) ≤ Real.cos (10417/2048) ∧ Real.cos (10417/2048) ≤ (456720119/1250000000)) ∧ ((-9308599837/10000000000) ≤ Real.sin (10417/2048) ∧ Real.sin (10417/2048) ≤ (-2327149959/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-8845151493/10000000000) ≤ Real.cos (85/32) ∧ Real.cos (85/32) ≤ (-2211287873/2500000000)) ∧ ((4665114691/10000000000) ≤ Real.sin (85/32) ∧ Real.sin (85/32) ≤ (1166278673/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((88746267/100000000) ≤ Real.cos (11887/2048) ∧ Real.cos (11887/2048) ≤ (8874626701/10000000000)) ∧ ((-115219901/250000000) ≤ Real.sin (11887/2048) ∧ Real.sin (11887/2048) ≤ (-4608796039/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-1148717949/2000000000) ≤ Real.cos (2235/1024) ∧ Real.cos (2235/1024) ≤ (-358974359/625000000)) ∧ ((8186035477/10000000000) ≤ Real.sin (2235/1024) ∧ Real.sin (2235/1024) ≤ (4093017739/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((1833351611/2000000000) ≤ Real.cos (6013/1024) ∧ Real.cos (6013/1024) ≤ (1145844757/1250000000)) ∧ ((-3996316649/10000000000) ≤ Real.sin (6013/1024) ∧ Real.sin (6013/1024) ≤ (-499539581/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((2286765897/2500000000) ≤ Real.cos (213/512) ∧ Real.cos (213/512) ≤ (9147063589/10000000000)) ∧ ((1010297843/2500000000) ≤ Real.sin (213/512) ∧ Real.sin (213/512) ≤ (4041191373/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((6805760103/10000000000) ≤ Real.cos (699/128) ∧ Real.cos (699/128) ≤ (850720013/1250000000)) ∧ ((-7326774831/10000000000) ≤ Real.sin (699/128) ∧ Real.sin (699/128) ≤ (-732677483/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((-9987360231/10000000000) ≤ Real.cos (6331/2048) ∧ Real.cos (6331/2048) ≤ (-998736023/1000000000)) ∧ ((6282859/125000000) ≤ Real.sin (6331/2048) ∧ Real.sin (6331/2048) ≤ (502628721/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((4999927399/5000000000) ≤ Real.cos (12879/2048) ∧ Real.cos (12879/2048) ≤ (9999854799/10000000000)) ∧ ((26944427/5000000000) ≤ Real.sin (12879/2048) ∧ Real.sin (12879/2048) ≤ (10777771/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((1950204351/2000000000) ≤ Real.cos (6205/1024) ∧ Real.cos (6205/1024) ≤ (2437755439/2500000000)) ∧ ((-277195067/1250000000) ≤ Real.sin (6205/1024) ∧ Real.sin (6205/1024) ≤ (-443512107/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((945593129/1250000000) ≤ Real.cos (365/512) ∧ Real.cos (365/512) ≤ (7564745033/10000000000)) ∧ ((1308046369/2000000000) ≤ Real.sin (365/512) ∧ Real.sin (365/512) ≤ (3270115923/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((4507147587/5000000000) ≤ Real.cos (11951/2048) ∧ Real.cos (11951/2048) ≤ (360571807/400000000)) ∧ ((-2164629443/5000000000) ≤ Real.sin (11951/2048) ∧ Real.sin (11951/2048) ≤ (-865851777/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((-927066251/1000000000) ≤ Real.cos (7221/2048) ∧ Real.cos (7221/2048) ≤ (-9270662509/10000000000)) ∧ ((-3748975413/10000000000) ≤ Real.sin (7221/2048) ∧ Real.sin (7221/2048) ≤ (-937243853/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((4413409541/5000000000) ≤ Real.cos (501/1024) ∧ Real.cos (501/1024) ≤ (8826819083/10000000000)) ∧ ((4699709021/10000000000) ≤ Real.sin (501/1024) ∧ Real.sin (501/1024) ≤ (2349854511/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((2498325437/2500000000) ≤ Real.cos (12793/2048) ∧ Real.cos (12793/2048) ≤ (9993301749/10000000000)) ∧ ((-36595103/1000000000) ≤ Real.sin (12793/2048) ∧ Real.sin (12793/2048) ≤ (-365951029/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((5320591829/10000000000) ≤ Real.cos (517/512) ∧ Real.cos (517/512) ≤ (532059183/1000000000)) ∧ ((1693414333/2000000000) ≤ Real.sin (517/512) ∧ Real.sin (517/512) ≤ (4233535833/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((1994640587/2000000000) ≤ Real.cos (6359/1024) ∧ Real.cos (6359/1024) ≤ (1246650367/1250000000)) ∧ ((-365794757/5000000000) ≤ Real.sin (6359/1024) ∧ Real.sin (6359/1024) ≤ (-731589513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((-1707641947/2500000000) ≤ Real.cos (8111/2048) ∧ Real.cos (8111/2048) ≤ (-6830567787/10000000000)) ∧ ((-1460730553/2000000000) ≤ Real.sin (8111/2048) ∧ Real.sin (8111/2048) ≤ (-1825913191/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((703378577/1250000000) ≤ Real.cos (1993/2048) ∧ Real.cos (1993/2048) ≤ (5627028617/10000000000)) ∧ ((8266592341/10000000000) ≤ Real.sin (1993/2048) ∧ Real.sin (1993/2048) ≤ (4133296171/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-254668333/312500000) ≤ Real.cos (1925/512) ∧ Real.cos (1925/512) ≤ (-1629877331/2000000000)) ∧ ((-1448868031/2500000000) ≤ Real.sin (1925/512) ∧ Real.sin (1925/512) ≤ (-5795472123/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((9886393539/10000000000) ≤ Real.cos (309/2048) ∧ Real.cos (309/2048) ≤ (494319677/500000000)) ∧ ((1503071117/10000000000) ≤ Real.sin (309/2048) ∧ Real.sin (309/2048) ≤ (751535559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((261094349/1000000000) ≤ Real.cos (669/512) ∧ Real.cos (669/512) ≤ (2610943491/10000000000)) ∧ ((150830201/156250000) ≤ Real.sin (669/512) ∧ Real.sin (669/512) ≤ (1930626573/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((298425171/312500000) ≤ Real.cos (617/2048) ∧ Real.cos (617/2048) ≤ (9549605473/10000000000)) ∧ ((2967327977/10000000000) ≤ Real.sin (617/2048) ∧ Real.sin (617/2048) ≤ (1483663989/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-194752831/625000000) ≤ Real.cos (4501/1024) ∧ Real.cos (4501/1024) ≤ (-623209059/2000000000)) ∧ ((-4751059401/5000000000) ≤ Real.sin (4501/1024) ∧ Real.sin (4501/1024) ≤ (-9502118801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((1135198349/10000000000) ≤ Real.cos (373/256) ∧ Real.cos (373/256) ≤ (22703967/200000000)) ∧ ((9935357301/10000000000) ≤ Real.sin (373/256) ∧ Real.sin (373/256) ≤ (4967678651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-4139094143/10000000000) ≤ Real.cos (8777/2048) ∧ Real.cos (8777/2048) ≤ (-2069547071/5000000000)) ∧ ((-1820636149/2000000000) ≤ Real.sin (8777/2048) ∧ Real.sin (8777/2048) ≤ (-1137897593/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (23891/1440) ≤ t) (h4 : t ≤ (607/36)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (23891/1440) ≤ t ∧ t ≤ (607/36) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (919998849485300193/80000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (210370169300213119/18000000000000000) := imul_nn (919998849485300193/80000000000000000) (210370169300213119/18000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2735105/524288) (2833407/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2719/512) (49151/524288) (by norm_num) hx2
  have hc2r : (2415877947/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (3202960899/5000000000) := cos_encl2 _ (2719/512) (isub (2415877947/5000000000) (3202960899/5000000000) (imul_nn (5606466081/10000000000) (5631211611/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-774710187/10000000000) (774710187/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-4395829399/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7699514299/10000000000) := sin_encl2 _ (2719/512) (iadd (-4395829399/5000000000) (-7699514299/10000000000) (imul_py (-165274869/200000000) (-8227429647/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-131978837/2500000000) (131978837/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (2415877947/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3202960899/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-4395829399/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7699514299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (114919143/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1132417953/2500000000) := imul_nn (114919143/400000000) (1132417953/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-310832151/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4578157529/10000000000) := imul_px (-310832151/500000000) (-4578157529/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (514919143/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3632417953/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-310832151/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4578157529/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (13123473094273774799/720000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (666857659222082393/36000000000000000) := imul_nn (13123473094273774799/720000000000000000) (666857659222082393/36000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2967823/524288) (3123441/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (11897/2048) (77809/524288) (by norm_num) hx3
  have hc3r : (8121498183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4787285929/5000000000) := cos_encl2 _ (11897/2048) (isub (8121498183/10000000000) (4787285929/5000000000) (imul_nn (1099880667/1250000000) (1779404941/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-677547153/10000000000) (677547153/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1471451423/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1597366781/5000000000) := sin_encl2 _ (11897/2048) (iadd (-1471451423/2500000000) (-1597366781/5000000000) (imul_py (-4565408133/10000000000) (-4515131121/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-1320397559/10000000000) (1320397559/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (8121498183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4787285929/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1471451423/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1597366781/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1781414887/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (5527883253/10000000000) := imul_nn (1781414887/5000000000) (5527883253/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-3398172493/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-175187687/1250000000) := imul_px (-3398172493/10000000000) (-175187687/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (16435808349/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4011511013/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-9614815513/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-239186361/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (5519993096915504263/240000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (42074033860015673/1800000000000000) := imul_nn (5519993096915504263/240000000000000000) (42074033860015673/1800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (4352023/1048576) (4745193/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (2221/512) (196585/1048576) (by norm_num) hx4
  have hc4r : (-5402898929/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-462232077/2500000000) := cos_encl2 _ (2221/512) (isub (-5402898929/10000000000) (-462232077/2500000000) (imul_py (-3658056989/10000000000) (-449221281/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-87242097/500000000) (87242097/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-9992717883/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-845754719/1000000000) := sin_encl2 _ (2221/512) (iadd (-9992717883/10000000000) (-845754719/1000000000) (imul_py (-1861382487/2000000000) (-4571676319/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-85725681/1250000000) (85725681/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-5402898929/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-462232077/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-9992717883/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-845754719/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-2701450109/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-130738917/2000000000) := imul_px (-2701450109/10000000000) (-130738917/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4996360133/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2990193173/10000000000) := imul_px (-4996360133/10000000000) (-2990193173/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (85839739/62500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7579633/3906250) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-7305587823/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4484926099/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (12817027055313597599/480000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (97692881284803893/3600000000000000) := imul_nn (12817027055313597599/480000000000000000) (97692881284803893/3600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (1645285/1048576) (2101531/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3659/2048) (228123/1048576) (by norm_num) hx5
  have hc5r : (-4266609243/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (17113063/5000000000) := cos_encl2 _ (3659/2048) (isub (-4266609243/10000000000) (17113063/5000000000) (imul_py (-428306267/2000000000) (-1045425891/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-531269477/2500000000) (531269477/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9070939339/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (204678039/200000000) := sin_encl2 _ (3659/2048) (iadd (9070939339/10000000000) (204678039/200000000) (imul_nn (298026259/312500000) (9768001001/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-465900949/10000000000) (465900949/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4266609243/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (17113063/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9070939339/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (204678039/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1908086401/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (3061279/2000000000) := imul_px (-1908086401/10000000000) (3061279/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (2712842049/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4576741863/10000000000) := imul_nn (2712842049/10000000000) (4576741863/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (11826271839/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (31070667/16000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-11898333597/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-878622067/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (42806925479305147811/1440000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (217519599564393923/7200000000000000) := imul_nn (42806925479305147811/1440000000000000000) (217519599564393923/7200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (4817459/1048576) (5325261/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (9905/2048) (253901/1048576) (by norm_num) hx6
  have hc6r : (-9614919/80000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3639975727/10000000000) := cos_encl2 _ (9905/2048) (isub (-9614919/80000000) (3639975727/10000000000) (imul_nn (600460467/5000000000) (618594959/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2402785809/10000000000) (2402785809/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1277843087/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9332697263/10000000000) := sin_encl2 _ (9905/2048) (iadd (-1277843087/1250000000) (-9332697263/10000000000) (imul_py (-1240396617/1250000000) (-9632269023/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-3744647/125000000) (3744647/125000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-9614919/80000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3639975727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1277843087/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9332697263/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-245329721/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (371503589/2500000000) := imul_px (-245329721/5000000000) (371503589/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-4173419417/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2434408607/10000000000) := imul_px (-4173419417/10000000000) (-2434408607/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (11335612397/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (20905181231/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-8035876507/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-3413759471/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (46489739371058168689/1440000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (98430621706426319/3000000000000000) := imul_nn (46489739371058168689/1440000000000000000) (98430621706426319/3000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 5 (910591/1048576) (1462017/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2317/2048) (275713/1048576) (by norm_num) hx7
  have hc7r : (1727761199/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (414623791/625000000) := cos_encl2 _ (2317/2048) (isub (1727761199/10000000000) (414623791/625000000) (imul_nn (4107336013/10000000000) (2127202921/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-1189787407/5000000000) (1189787407/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (3809182599/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1016851879/1000000000) := sin_encl2 _ (2317/2048) (iadd (3809182599/5000000000) (1016851879/1000000000) (imul_nn (8737020401/10000000000) (9049863587/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-1118655203/10000000000) (1118655203/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1727761199/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (414623791/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (3809182599/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1016851879/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (200738149/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2507409951/10000000000) := imul_nn (200738149/5000000000) (2507409951/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (442565943/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1921670149/5000000000) := imul_nn (442565943/2500000000) (1921670149/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2347417739/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11706295591/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7150744621/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-746044661/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-11706295591/10000000000) (-2934272173/10000000000) hM hS7 (by norm_num)
  have e2 := imul_px (-60284749791/2500000000) (-12377606247/2500000000) hT hI7 (by norm_num)
  have e3 := icmul (1405167043/5000000000) (17551869657/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (-250034960669/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (-2180801719/625000000) := iadd (-250034960669/10000000000) (-2180801719/625000000) (iadd (-50569058951/2000000000) (-52444697161/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (48682428127/2500000000) (394762301319/10000000000) hT hS7 (by norm_num)
  have f2 := imul_nx (746044661/10000000000) (7150744621/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (3097961601/2500000000) (13451691043/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (160675585801/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (190812205127/5000000000) := isub (160675585801/10000000000) (190812205127/5000000000) (isub (187578967887/10000000000) (197008128329/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-78356561/625000000) (-50184537/5000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (29370397067/10000000000) (64802987803/10000000000) hT hi7 (by norm_num)
  have hY := iadd (28116692091/10000000000) (64702618729/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6660882107/10000000000) (8455543557/2000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-1921670149/10000000000) (-442565943/10000000000) hM hi7 (by norm_num)
  have hYI := isub (142068961/200000000) (22099693967/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2846720679013/10000000000) (-550770718557/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (21076388889/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-178447393957/2500000000) (-55280347283/5000000000) hw hr7 (by norm_num)
  have g2 := imul_nn (0) (16200746951/5000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-178447393957/2500000000) (-9769900083/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (21138858893/10000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-1094091630281/10000000000) (-487504724869/10000000000) hw hi7 (by norm_num)
  have hZI := isub (487504724869/10000000000) (557615244587/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-58176752997/2000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (-49881640223/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (144379519511/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (48918654959/1250000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (49881640223/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_neg (d := (49881640223/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (144379519511/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (1/2) (3/4) (607/36) (3170597/8388608) (49881640223/10000000000) (144379519511/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (23891/1440) ≤ t) (h4 : t ≤ (607/36)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (23891/1440) ≤ t ∧ t ≤ (607/36) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2r : (919998849485300193/80000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (210370169300213119/18000000000000000) := imul_nn (919998849485300193/80000000000000000) (210370169300213119/18000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2735105/524288) (2833407/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2719/512) (49151/524288) (by norm_num) hx2
  have hc2r : (2415877947/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (3202960899/5000000000) := cos_encl2 _ (2719/512) (isub (2415877947/5000000000) (3202960899/5000000000) (imul_nn (5606466081/10000000000) (5631211611/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-774710187/10000000000) (774710187/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-4395829399/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7699514299/10000000000) := sin_encl2 _ (2719/512) (iadd (-4395829399/5000000000) (-7699514299/10000000000) (imul_py (-165274869/200000000) (-8227429647/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-131978837/2500000000) (131978837/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (2415877947/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3202960899/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-4395829399/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7699514299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (2415877371/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1904492457/5000000000) := imul_nn (2415877371/10000000000) (1904492457/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-5227553003/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-3849756231/10000000000) := imul_px (-5227553003/10000000000) (-3849756231/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (12415877371/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6904492457/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5227553003/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-3849756231/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp20 rp21 h1 h2
  have hx3r : (13123473094273774799/720000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (666857659222082393/36000000000000000) := imul_nn (13123473094273774799/720000000000000000) (666857659222082393/36000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2967823/524288) (3123441/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (11897/2048) (77809/524288) (by norm_num) hx3
  have hc3r : (8121498183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4787285929/5000000000) := cos_encl2 _ (11897/2048) (isub (8121498183/10000000000) (4787285929/5000000000) (imul_nn (1099880667/1250000000) (1779404941/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-677547153/10000000000) (677547153/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-1471451423/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1597366781/5000000000) := sin_encl2 _ (11897/2048) (iadd (-1471451423/2500000000) (-1597366781/5000000000) (imul_py (-4565408133/10000000000) (-4515131121/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-1320397559/10000000000) (1320397559/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (8121498183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4787285929/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-1471451423/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1597366781/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2707164931/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4200283261/10000000000) := imul_nn (2707164931/10000000000) (4200283261/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-258205291/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1064910743/10000000000) := imul_px (-258205291/1000000000) (-1064910743/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (7561521151/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (720370727/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-7809605913/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-2457333487/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp22 rp23 h1 h2
  have hx4r : (5519993096915504263/240000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (42074033860015673/1800000000000000) := imul_nn (5519993096915504263/240000000000000000) (42074033860015673/1800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (4352023/1048576) (4745193/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (2221/512) (196585/1048576) (by norm_num) hx4
  have hc4r : (-5402898929/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-462232077/2500000000) := cos_encl2 _ (2221/512) (isub (-5402898929/10000000000) (-462232077/2500000000) (imul_py (-3658056989/10000000000) (-449221281/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-87242097/500000000) (87242097/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-9992717883/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-845754719/1000000000) := sin_encl2 _ (2221/512) (iadd (-9992717883/10000000000) (-845754719/1000000000) (imul_py (-1861382487/2000000000) (-4571676319/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-85725681/1250000000) (85725681/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-5402898929/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-462232077/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-9992717883/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-845754719/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-238776751/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-28889491/625000000) := imul_px (-238776751/1250000000) (-28889491/625000000) hp4 hc4 (by norm_num)
  have hi4 : (-1766480359/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2114385789/10000000000) := imul_px (-1766480359/5000000000) (-2114385789/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (6606414147/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17547036319/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-11342566631/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-7029052763/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-109668977/250000000) (0) hM hS4 (by norm_num)
  have e2 := imul_px (-191248276251/10000000000) (-116618819139/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (-238776751/312500000) (-28889491/156250000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (-203275891363/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (-118467746563/10000000000) := iadd (-203275891363/10000000000) (-118467746563/10000000000) (iadd (-195635035331/10000000000) (-116618819139/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (109606833601/5000000000) (147931264523/5000000000) hT hS4 (by norm_num)
  have f2 := imul_nx (0) (1417820829/5000000000) hM hI4 (by norm_num)
  have f3 := icmul (-1766480359/1250000000) (-2114385789/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (2248355687/100000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (154997185959/5000000000) := isub (2248355687/100000000) (154997185959/5000000000) (isub (27047253193/1250000000) (147931264523/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (238776751/5000000000) hM hr4 (by norm_num)
  have u2 := imul_px (-29784821609/5000000000) (-8769928973/2500000000) hT hi4 (by norm_num)
  have hY := iadd (-29784821609/5000000000) (-3460216239/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6441666127/2000000000) (-7668875883/10000000000) hT hr4 (by norm_num)
  have v2 := imul_nx (0) (44162009/500000000) hM hi4 (by norm_num)
  have hYI := isub (-6618314163/2000000000) (-7668875883/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2845470679013/10000000000) (-550520718557/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (82954861111/10000000000) (21076388889/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (994016459/78125000) (543545795041/10000000000) hw hr4 (by norm_num)
  have g2 := imul_px (-29784821609/5000000000) (-8769928973/5000000000) hwi hi4 (by norm_num)
  have hZ := iadd (33832231767/5000000000) (105201187419/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-8052082659/2500000000) (-3834437941/10000000000) hwi hr4 (by norm_num)
  have g4 := imul_nx (582006591933/10000000000) (502646806659/5000000000) hw hi4 (by norm_num)
  have hZI := isub (-518750971977/5000000000) (-292920514937/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-36913026769/2000000000) ≤ PRe2 4 σ t ∧ PRe2 4 σ t ≤ (-77724467931/10000000000) := PRe2_encl 4 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (25881922851/1250000000) ≤ PIm2 4 σ t ∧ PIm2 4 σ t ≤ (314335135871/10000000000) := PIm2_encl 4 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (77724467931/10000000000)^2 ≤ PRe2 4 σ t ^ 2 := sq_lo_neg (d := (77724467931/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (25881922851/1250000000)^2 ≤ PIm2 4 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 4 σ t (3/4) (1) (607/36) (1482911/4194304) (77724467931/10000000000) (25881922851/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (607/36) ≤ t) (h4 : t ≤ (2741/160)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (607/36) ≤ t ∧ t ≤ (2741/160) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (23374463255517861/2000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (949958210958622997/80000000000000000) := imul_nn (23374463255517861/2000000000000000) (949958210958622997/80000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (5666319/1048576) (5862897/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (11259/2048) (98289/1048576) (by norm_num) hx2
  have hc2r : (1593857791/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (7732414459/10000000000) := cos_encl2 _ (11259/2048) (isub (1593857791/2500000000) (7732414459/10000000000) (imul_nn (879799261/1250000000) (1413890307/2000000000) pt24.1 hd2.1 (by norm_num)) (imul_nx (-165740731/2500000000) (165740731/2500000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7735343673/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-159473803/250000000) := sin_encl2 _ (11259/2048) (iadd (-7735343673/10000000000) (-159473803/250000000) (imul_py (-176817093/250000000) (-7041612073/10000000000) pt24.2 hd2.1 (by norm_num)) (imul_px (-662659953/10000000000) (662659953/10000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (1593857791/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7732414459/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7735343673/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-159473803/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (3187714821/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1366910997/2500000000) := imul_nn (3187714821/10000000000) (1366910997/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-683714407/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-3189475299/10000000000) := imul_px (-683714407/1250000000) (-3189475299/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (13187714821/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3866910997/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-683714407/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-3189475299/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (333428829610488523/18000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3011296283241726259/160000000000000000) := imul_nn (333428829610488523/18000000000000000) (3011296283241726259/160000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (6246841/1048576) (6558279/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (12505/2048) (155719/1048576) (by norm_num) hx3
  have hc3r : (1184125251/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10105178913/10000000000) := cos_encl2 _ (12505/2048) (isub (1184125251/1250000000) (10105178913/10000000000) (imul_nn (1946963917/2000000000) (1230420167/1250000000) pt27.1 hd3.1 (by norm_num)) (imul_nx (-261817577/10000000000) (261817577/10000000000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-3224809911/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-28178837/1000000000) := sin_encl2 _ (12505/2048) (iadd (-3224809911/10000000000) (-28178837/1000000000) (imul_py (-88150973/500000000) (-1743578821/10000000000) pt27.2 hd3.1 (by norm_num)) (imul_px (-1461790451/10000000000) (1461790451/10000000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1184125251/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (10105178913/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-3224809911/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-28178837/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1578833009/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1458557367/2500000000) := imul_nn (1578833009/5000000000) (1458557367/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-930922707/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-93929417/10000000000) := imul_px (-930922707/5000000000) (-93929417/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16345380839/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1331367091/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-733156067/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-820851179/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (140246779533201251/6000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (189991642191602899/8000000000000000) := imul_nn (140246779533201251/6000000000000000) (189991642191602899/8000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (4744203/1048576) (5137397/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (4825/1024) (196597/1048576) (by norm_num) hx4
  have hc4r : (-58738877/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (93511459/500000000) := cos_encl2 _ (4825/1024) (isub (-58738877/312500000) (93511459/500000000) (imul_py (-4749179/10000000000) (-933141/2000000000) pt30.1 hd4.1 (by norm_num)) (imul_nx (-374978977/2000000000) (374978977/2000000000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2000177859/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227918361/1250000000) := sin_encl2 _ (4825/1024) (iadd (-2000177859/2000000000) (-1227918361/1250000000) (imul_py (-9999998873/10000000000) (-982423731/1000000000) pt30.2 hd4.1 (by norm_num)) (imul_nx (-445211/5000000000) (445211/5000000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-58738877/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (93511459/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2000177859/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1227918361/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-939822257/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (935114813/10000000000) := imul_px (-939822257/10000000000) (935114813/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-62505573/125000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-49116711/200000000) := imul_px (-62505573/125000000) (-49116711/200000000) hp4 hs4 (by norm_num)
  have hS4 : (7702779291/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (22236988269/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1233200651/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2869620133/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (325642937615644123/12000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (441146931798430759/16000000000000000) := imul_nn (325642937615644123/12000000000000000) (441146931798430759/16000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (2101521/1048576) (2557679/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2275/1024) (228079/1048576) (by norm_num) hx5
  have hc5r : (-7789316917/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-837028407/2000000000) := cos_encl2 _ (2275/1024) (isub (-7789316917/10000000000) (-837028407/2000000000) (imul_py (-6058893987/10000000000) (-1183112993/2000000000) pt33.1 hd5.1 (by norm_num)) (imul_px (-173042293/1000000000) (173042293/1000000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (3224702683/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4636688811/5000000000) := sin_encl2 _ (2275/1024) (iadd (3224702683/5000000000) (4636688811/5000000000) (imul_nn (3883647043/5000000000) (3977744451/5000000000) pt33.2 hd5.1 (by norm_num)) (imul_nx (-16473609/125000000) (16473609/125000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-7789316917/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-837028407/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (3224702683/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4636688811/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3483489777/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-418513929/5000000000) := imul_px (-3483489777/10000000000) (-418513929/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1289880227/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2073591079/5000000000) := imul_nn (1289880227/10000000000) (2073591079/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (2384413761/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (21399960411/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-11042126283/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-398014527/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (1087597997820862447/36000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (982242541031307649/32000000000000000) := imul_nn (1087597997820862447/36000000000000000) (982242541031307649/32000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (1331241/262144) (1458135/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (681/128) (63447/262144) (by norm_num) hx6
  have hc6r : (1778836621/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7698320323/10000000000) := cos_encl2 _ (681/128) (isub (1778836621/5000000000) (7698320323/10000000000) (imul_nn (1386087783/2500000000) (5711642433/10000000000) pt36.1 hd6.1 (by norm_num)) (imul_nx (-198667789/1000000000) (198667789/1000000000) pt36.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9590753067/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6585543977/10000000000) := sin_encl2 _ (681/128) (iadd (-9590753067/10000000000) (-6585543977/10000000000) (imul_py (-410417899/500000000) (-995992383/1250000000) pt36.2 hd6.1 (by norm_num)) (imul_px (-1382395087/10000000000) (1382395087/10000000000) pt36.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1778836621/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7698320323/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9590753067/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6585543977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (296472487/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (392853393/1250000000) := imul_nn (296472487/5000000000) (392853393/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-391540983/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-68599351/625000000) := imul_px (-391540983/1000000000) (-68599351/625000000) hp6 hs6 (by norm_num)
  have hS6 : (12515013779/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4908557511/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-14957536113/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-672411931/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7r : (1181167460476008053/36000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1333434929640763791/40000000000000000) := imul_nn (1181167460476008053/36000000000000000) (1333434929640763791/40000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 5 (1462005/1048576) (2013451/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1697/1024) (275723/1048576) (by norm_num) hx7
  have hc7r : (-8707277/25000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1786300349/10000000000) := cos_encl2 _ (1697/1024) (isub (-8707277/25000000) (1786300349/10000000000) (imul_py (-215806669/2500000000) (-33335351/400000000) pt39.1 hd7.1 (by norm_num)) (imul_px (-654921031/2500000000) (654921031/2500000000) pt39.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4695632007/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2547414431/2500000000) := sin_encl2 _ (1697/1024) (iadd (4695632007/5000000000) (2547414431/2500000000) (imul_nn (480912471/500000000) (4981336159/5000000000) pt39.2 hd7.1 (by norm_num)) (imul_nx (-113492703/5000000000) (113492703/5000000000) pt39.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-8707277/25000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1786300349/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4695632007/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2547414431/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1316417043/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (337579163/5000000000) := imul_px (-1316417043/10000000000) (337579163/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (268321589/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (962832517/2500000000) := imul_nn (268321589/2000000000) (962832517/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (87489037/78125000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (25217945881/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1701991021/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (145210293/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-12608972941/10000000000) (0) hM hS7 (by norm_num)
  have e2 := imul_px (-233257869429/10000000000) (310954229/156250000) hT hI7 (by norm_num)
  have e3 := icmul (-9214919301/10000000000) (2363054141/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (-255081761671/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (12313589469/5000000000) := iadd (-255081761671/10000000000) (12313589469/5000000000) (iadd (-24586684237/1000000000) (310954229/156250000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (94410391927/5000000000) (216007467687/5000000000) hT hS7 (by norm_num)
  have f2 := imul_nx (-145210293/2500000000) (1701991021/2500000000) hM hI7 (by norm_num)
  have f3 := icmul (1878251123/2000000000) (6739827619/2500000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (77526754647/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (423204520931/10000000000) := isub (77526754647/5000000000) (423204520931/10000000000) (isub (18201281977/1000000000) (216297888273/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-337579163/10000000000) (329104261/5000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (5655250157/2500000000) (16494524557/2500000000) hT hi7 (by norm_num)
  have hY := iadd (4456684293/2000000000) (266545227/40000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5637967367/2500000000) (11566306073/10000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-962832517/5000000000) (0) hM hi7 (by norm_num)
  have hYI := isub (-5637967367/2500000000) (13491971107/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-7525881/25600) (-710742669753/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (2741/160) hT h2s (by norm_num)
  have g1 := imul_nx (-6202589377/312500000) (48374990293/1250000000) hw hr7 (by norm_num)
  have g2 := imul_nn (0) (16494524557/2500000000) hwi hi7 (by norm_num)
  have hZ := iadd (-6202589377/312500000) (113244505143/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5637967367/2500000000) (11566306073/10000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-1132212960293/10000000000) (-95353801259/2500000000) hw hi7 (by norm_num)
  have hZI := isub (22428958473/625000000) (571889633183/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-145381403119/5000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (18878063689/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (76289853153/5000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (448096875503/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_zero
  have hdI : (76289853153/5000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (1/2) (1) (2741/160) (3170597/8388608) (0) (76289853153/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (2741/160) ≤ t) (h4 : t ≤ (12529/720)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2741/160) ≤ t ∧ t ≤ (12529/720) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (949958210956128687/80000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4342220512623344593/360000000000000000) := imul_nn (949958210956128687/80000000000000000) (4342220512623344593/360000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2931447/524288) (3029769/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (11643/2048) (49161/524288) (by norm_num) hx2
  have hc2r : (481224443/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (2197979407/2500000000) := cos_encl2 _ (11643/2048) (isub (481224443/625000000) (2197979407/2500000000) (imul_nn (4113794841/5000000000) (4131959517/5000000000) pt42.1 hd2.1 (by norm_num)) (imul_nx (-263999297/5000000000) (263999297/5000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1281167641/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2415657599/5000000000) := sin_encl2 _ (11643/2048) (iadd (-1281167641/2000000000) (-2415657599/5000000000) (imul_py (-1126190787/2000000000) (-1401549867/2500000000) pt42.2 hd2.1 (by norm_num)) (imul_px (-77488427/1000000000) (77488427/1000000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (481224443/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2197979407/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1281167641/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2415657599/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (1924897313/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6216826041/10000000000) := imul_nn (1924897313/5000000000) (6216826041/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-2264806351/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2415657023/10000000000) := imul_px (-2264806351/5000000000) (-2415657023/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (6924897313/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16216826041/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-2264806351/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2415657023/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (1505648141618367449/80000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (13764513364733888471/720000000000000000) := imul_nn (1505648141618367449/80000000000000000) (13764513364733888471/720000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (6558035/1048576) (6869677/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (13113/2048) (155821/1048576) (by norm_num) hx3
  have hc3r : (602594401/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5052941379/5000000000) := cos_encl2 _ (13113/2048) (isub (602594401/625000000) (5052941379/5000000000) (imul_nn (245472113/250000000) (4964254327/5000000000) pt43.1 hd3.1 (by norm_num)) (imul_px (-22171763/1250000000) (22171763/1250000000) pt43.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-147482769/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (266901571/1000000000) := sin_encl2 _ (13113/2048) (iadd (-147482769/5000000000) (266901571/1000000000) (imul_nn (1180435527/10000000000) (238722929/2000000000) pt43.2 hd3.1 (by norm_num)) (imul_px (-295080213/2000000000) (295080213/2000000000) pt43.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (602594401/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5052941379/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-147482769/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (266901571/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (401729433/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2917317917/5000000000) := imul_nn (401729433/1250000000) (2917317917/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-170298483/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1540957389/10000000000) := imul_px (-170298483/10000000000) (1540957389/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1706363009/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (35282339/16000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-939982237/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-437349817/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (1899916421913531939/80000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (868444102524112631/36000000000000000) := imul_nn (1899916421913531939/80000000000000000) (868444102524112631/36000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (5136927/1048576) (5530081/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10417/2048) (196577/1048576) (by norm_num) hx4
  have hc4r : (368893533/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5398848223/10000000000) := cos_encl2 _ (10417/2048) (isub (368893533/2000000000) (5398848223/10000000000) (imul_nn (448694367/1250000000) (456720119/1250000000) pt44.1 hd4.1 (by norm_num)) (imul_nx (-1745087271/10000000000) (1745087271/10000000000) pt44.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-9993571997/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-423002577/500000000) := sin_encl2 _ (10417/2048) (iadd (-9993571997/10000000000) (-423002577/500000000) (imul_py (-9308599837/10000000000) (-91450237/100000000) pt44.2 hd4.1 (by norm_num)) (imul_px (-1070269/15625000) (1070269/15625000) pt44.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (368893533/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5398848223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-9993571997/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-423002577/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (57639587/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (674856189/2500000000) := imul_nn (57639587/1250000000) (674856189/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-499678719/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-528752969/2500000000) := imul_px (-499678719/1000000000) (-528752969/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (8762373393/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (24750886631/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-77573587/80000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-298971151/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (4411469317979310747/160000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2016464760489798971/72000000000000000) := imul_nn (4411469317979310747/160000000000000000) (2016464760489798971/72000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (2557247/1048576) (3013313/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (85/32) (228033/1048576) (by norm_num) hx5
  have hc5r : (-394386813/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1524295281/2000000000) := cos_encl2 _ (85/32) (isub (-394386813/400000000) (-1524295281/2000000000) (imul_py (-8845151493/10000000000) (-8635995237/10000000000) pt45.1 hd5.1 (by norm_num)) (imul_px (-63407427/625000000) (63407427/625000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (2631253227/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (102947857/156250000) := sin_encl2 _ (85/32) (iadd (2631253227/10000000000) (102947857/156250000) (imul_nn (4554801383/10000000000) (1166278673/2500000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-480887039/2500000000) (480887039/2500000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-394386813/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1524295281/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (2631253227/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (102947857/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4409380327/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1524294281/10000000000) := imul_px (-4409380327/10000000000) (-1524294281/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (5262503/100000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (589308149/2000000000) := imul_nn (5262503/100000000) (589308149/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (13115366459/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (464531847/200000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-366817923/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-8634153/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (4911212705151538661/160000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4489790877993890381/144000000000000000) := imul_nn (4911212705151538661/160000000000000000) (4489790877993890381/144000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (1458053/262144) (1585019/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (11887/2048) (63483/262144) (by norm_num) hx6
  have hc6r : (3749146573/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990731587/10000000000) := cos_encl2 _ (11887/2048) (isub (3749146573/5000000000) (9990731587/10000000000) (imul_nn (538399877/625000000) (8874626701/10000000000) pt46.1 hd6.1 (by norm_num)) (imul_nx (-558052443/5000000000) (558052443/5000000000) pt46.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-270318017/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-581124743/2500000000) := sin_encl2 _ (11887/2048) (iadd (-270318017/400000000) (-581124743/2500000000) (imul_py (-115219901/250000000) (-4473653357/10000000000) pt46.2 hd6.1 (by norm_num)) (imul_px (-429830877/2000000000) (429830877/2000000000) pt46.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3749146573/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9990731587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-270318017/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-581124743/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (312428583/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (4078700431/10000000000) := imul_nn (312428583/2500000000) (4078700431/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-551784523/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-3099329/80000000) := imul_px (-551784523/2000000000) (-3099329/80000000) hp6 hs6 (by norm_num)
  have hS6 : (14365080791/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (27305292781/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1192937069/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-43058689/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7r : (5333739718558052839/160000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2031692354793764993/60000000000000000) := imul_nn (5333739718558052839/160000000000000000) (2031692354793764993/60000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 5 (1006431/524288) (1282209/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2235/1024) (137889/524288) (by norm_num) hx7
  have hc7r : (-7896536687/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3392000003/10000000000) := cos_encl2 _ (2235/1024) (isub (-7896536687/10000000000) (-3392000003/10000000000) (imul_py (-1148717949/2000000000) (-1108989389/2000000000) pt47.1 hd7.1 (by norm_num)) (imul_px (-1076473471/5000000000) (1076473471/5000000000) pt47.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (399521407/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9696613341/10000000000) := sin_encl2 _ (2235/1024) (iadd (399521407/625000000) (9696613341/10000000000) (imul_nn (63223363/80000000) (4093017739/5000000000) pt47.2 hd7.1 (by norm_num)) (imul_nx (-1510577863/10000000000) (1510577863/10000000000) pt47.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-7896536687/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3392000003/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (399521407/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9696613341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-23317277/78125000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-96914199/2000000000) := imul_px (-23317277/78125000) (-96914199/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (91319097/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3664976737/10000000000) := imul_nn (91319097/1000000000) (3664976737/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2276093867/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13410360893/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-275404493/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3234389847/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-13410360893/10000000000) (0) hM hS7 (by norm_num)
  have e2 := imul_px (-95848413689/5000000000) (28141437773/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (-163220939/78125000) (-678399393/2000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (-225999468463/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (52890878581/10000000000) := iadd (-225999468463/10000000000) (52890878581/10000000000) (iadd (-205107188271/10000000000) (28141437773/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38992333059/2000000000) (466717810079/10000000000) hT hS7 (by norm_num)
  have f2 := imul_nx (-404298731/2500000000) (275404493/500000000) hM hI7 (by norm_num)
  have f3 := icmul (639233679/1000000000) (25654837159/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (40949684569/2500000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (461942668213/10000000000) := isub (40949684569/2500000000) (461942668213/10000000000) (isub (37890715087/2000000000) (468335005003/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (23317277/156250000) hM hr7 (by norm_num)
  have u2 := imul_nn (3911025701/2500000000) (6377568547/1000000000) hT hi7 (by norm_num)
  have hY := iadd (3911025701/2500000000) (32633995599/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-51936384629/10000000000) (-4150653429/5000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-1832488369/10000000000) (0) hM hi7 (by norm_num)
  have hYI := isub (-51936384629/10000000000) (-6468818489/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-189567709539/625000000) (-7513081/25600) hm hsq (by norm_num)
  have hwi := imul_nn (0) (174013888889/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (17776470389/1250000000) (7242060257/80000000) hw hr7 (by norm_num)
  have g2 := imul_nn (0) (6377568547/1000000000) hwi hi7 (by norm_num)
  have hZ := iadd (17776470389/1250000000) (193806643519/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-51936384629/10000000000) (0) hwi hr7 (by norm_num)
  have g4 := imul_py (-8892943943/80000000) (-134001518087/5000000000) hw hi7 (by norm_num)
  have hZI := isub (43213330309/2000000000) (8892943943/80000000) g3 g4 (by norm_num)
  have hPR2 : (-256940466883/10000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (56604936913/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (84802684781/5000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (501144408063/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_zero
  have hdI : (84802684781/5000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (1/2) (1) (12529/720) (3170597/8388608) (0) (84802684781/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (12529/720) ≤ t) (h4 : t ≤ (25447/1440)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (12529/720) ≤ t ∧ t ≤ (25447/1440) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (482468945845771467/40000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (8819258151865771399/720000000000000000) := imul_nn (482468945845771467/40000000000000000) (8819258151865771399/720000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1514761/262144) (1563895/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6013/1024) (24567/262144) (by norm_num) hx2
  have hc2r : (1750397293/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (477063777/500000000) := cos_encl2 _ (6013/1024) (isub (1750397293/2000000000) (477063777/500000000) (imul_nn (9126503949/10000000000) (1145844757/1250000000) pt48.1 hd2.1 (by norm_num)) (imul_nx (-93629371/2500000000) (93629371/2500000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2427692751/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-779924679/2500000000) := sin_encl2 _ (6013/1024) (iadd (-2427692751/5000000000) (-779924679/2500000000) (imul_py (-3996316649/10000000000) (-3978767569/10000000000) pt48.2 hd2.1 (by norm_num)) (imul_px (-859068853/10000000000) (859068853/10000000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (1750397293/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (477063777/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2427692751/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-779924679/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (4375992189/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6746702227/10000000000) := imul_nn (4375992189/10000000000) (6746702227/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-429159603/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-779924493/5000000000) := imul_px (-429159603/1250000000) (-779924493/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14375992189/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16746702227/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-429159603/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-779924493/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (6882256682355536581/360000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (27956386909760017553/1440000000000000000) := imul_nn (6882256682355536581/360000000000000000) (27956386909760017553/1440000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (8763/32768) (18501/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (213/512) (4869/32768) (by norm_num) hx3
  have hc3r : (2111400883/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9747544571/10000000000) := cos_encl2 _ (213/512) (isub (2111400883/2500000000) (9747544571/10000000000) (imul_nn (4523042257/5000000000) (9147063589/10000000000) pt49.1 hd3.1 (by norm_num)) (imul_px (-300240491/5000000000) (300240491/5000000000) pt49.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (659353907/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1350088589/2500000000) := sin_encl2 _ (213/512) (iadd (659353907/2500000000) (1350088589/2500000000) (imul_nn (3996578611/10000000000) (4041191373/10000000000) pt49.2 hd3.1 (by norm_num)) (imul_px (-1359162983/10000000000) (1359162983/10000000000) pt49.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2111400883/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (9747544571/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (659353907/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1350088589/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1407600001/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1406937281/2500000000) := imul_nn (1407600001/5000000000) (1406937281/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (35165527/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3117896951/10000000000) := imul_nn (35165527/400000000) (3117896951/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17191192191/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (22374451351/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-2554138649/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (311609593/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (2894813675076570797/120000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1763851630372024433/72000000000000000) := imul_nn (2894813675076570797/120000000000000000) (1763851630372024433/72000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (1382413/262144) (1480691/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (699/128) (49139/262144) (by norm_num) hx4
  have hc4r : (1062556787/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8179167043/10000000000) := cos_encl2 _ (699/128) (isub (1062556787/2000000000) (8179167043/10000000000) (imul_nn (3343095437/5000000000) (850720013/1250000000) pt50.1 hd4.1 (by norm_num)) (imul_nx (-1373406939/10000000000) (1373406939/10000000000) pt50.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4301258673/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1480577367/2500000000) := sin_encl2 _ (699/128) (iadd (-4301258673/5000000000) (-1480577367/2500000000) (imul_py (-7326774831/10000000000) (-7198051983/10000000000) pt50.2 hd4.1 (by norm_num)) (imul_px (-255148503/2000000000) (255148503/2000000000) pt50.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1062556787/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8179167043/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4301258673/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1480577367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (26563907/200000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4089584497/10000000000) := imul_nn (26563907/200000000) (4089584497/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4301259699/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1480576661/10000000000) := imul_px (-4301259699/10000000000) (-1480576661/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18519387541/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3308004481/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1713849587/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (9683913/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (6721549201625049781/240000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4095536655773319053/144000000000000000) := imul_nn (6721549201625049781/240000000000000000) (4095536655773319053/144000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (376663/131072) (433705/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (6331/2048) (28521/131072) (by norm_num) hx5
  have hc5r : (-10096731217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9641544119/10000000000) := cos_encl2 _ (6331/2048) (isub (-10096731217/10000000000) (-9641544119/10000000000) (imul_py (-9987360231/10000000000) (-1950183021/2000000000) pt51.1 hd5.1 (by norm_num)) (imul_px (-54685493/5000000000) (54685493/5000000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1682499959/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (668964487/2500000000) := sin_encl2 _ (6331/2048) (iadd (-1682499959/10000000000) (668964487/2500000000) (imul_nn (122682317/2500000000) (502628721/10000000000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-2173229227/10000000000) (2173229227/10000000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-10096731217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9641544119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1682499959/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (668964487/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2257698611/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1928307559/10000000000) := imul_px (-2257698611/5000000000) (-1928307559/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-188109287/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1196680519/10000000000) := imul_px (-188109287/2500000000) (1196680519/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14003990319/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (24535728289/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-950979437/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1274151823/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (22448954389946599009/720000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (9118980642693792683/288000000000000000) := imul_nn (22448954389946599009/720000000000000000) (9118980642693792683/288000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 4 (6340067/1048576) (6848029/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12879/2048) (253981/1048576) (by norm_num) hx6
  have hc6r : (9693465449/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10012907497/10000000000) := cos_encl2 _ (12879/2048) (isub (9693465449/10000000000) (10012907497/10000000000) (imul_nn (9706518147/10000000000) (9999854799/10000000000) pt52.1 hd6.1 (by norm_num)) (imul_px (-6526349/5000000000) (6526349/5000000000) pt52.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2369808323/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2476005251/10000000000) := sin_encl2 _ (12879/2048) (iadd (-2369808323/10000000000) (2476005251/10000000000) (imul_nn (52308073/10000000000) (10777771/2000000000) pt52.2 hd6.1 (by norm_num)) (imul_px (-605529099/2500000000) (605529099/2500000000) pt52.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9693465449/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (10012907497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2369808323/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2476005251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (807788017/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (4087753711/10000000000) := imul_nn (807788017/5000000000) (4087753711/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-193494103/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1010825243/10000000000) := imul_px (-193494103/2000000000) (1010825243/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (15619566353/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (14311741/5000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-8575306011/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1142488533/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-14311741/10000000) (0) hM hS6 (by norm_num)
  have e2 := imul_px (-151538758377/10000000000) (20189517847/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (2423364051/2500000000) (12263261133/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (-156157043173/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (1622638949/250000000) := iadd (-156157043173/10000000000) (1622638949/250000000) (iadd (-165850499377/10000000000) (20189517847/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8493817137/312500000) (25291032863/500000000) hT hS6 (by norm_num)
  have f2 := imul_nx (-1142488533/10000000000) (2143826503/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (-580482309/1000000000) (3032475729/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (3268119299/125000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (512767968883/10000000000) := isub (3268119299/125000000) (512767968883/10000000000) (isub (133757247689/5000000000) (506963145793/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-255484607/1250000000) (0) hM hr6 (by norm_num)
  have u2 := imul_px (-17096682081/10000000000) (17862826361/10000000000) hT hi6 (by norm_num)
  have hY := iadd (-19140558937/10000000000) (17862826361/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (28113266847/10000000000) (72236853253/10000000000) hT hr6 (by norm_num)
  have v2 := imul_nx (-252706311/5000000000) (241867629/5000000000) hM hi6 (by norm_num)
  have hYI := isub (27629531589/10000000000) (581938127/80000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-390978617501/1250000000) (-3028083352623/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (88357638889/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-127857943569/1000000000) (-97841977869/2000000000) hw hr6 (by norm_num)
  have g2 := imul_px (-17096682081/10000000000) (17862826361/10000000000) hwi hi6 (by norm_num)
  have hZ := iadd (-1295676117771/10000000000) (-58918382873/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (72236853253/10000000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (-63233768967/2000000000) (302608227543/10000000000) hw hi6 (by norm_num)
  have hZI := isub (-302608227543/10000000000) (48550712261/1250000000) g3 g4 (by norm_num)
  have hPR2 : (-18308395799/1000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (16982337611/2500000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (55218879733/2500000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (252173863337/5000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_zero
  have hdI : (55218879733/2500000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (1/2) (1) (25447/1440) (856159/2097152) (0) (55218879733/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (25447/1440) ≤ t) (h4 : t ≤ (2153/120)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (25447/1440) ≤ t ∧ t ≤ (2153/120) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (979917572426957181/80000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (746172939873737801/60000000000000000) := imul_nn (979917572426957181/80000000000000000) (746172939873737801/60000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (6255577/1048576) (6452263/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6205/1024) (98343/1048576) (by norm_num) hx2
  have hc2r : (4750078899/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1991800107/2000000000) := cos_encl2 _ (6205/1024) (isub (4750078899/5000000000) (1991800107/2000000000) (imul_nn (9708136577/10000000000) (2437755439/2500000000) pt53.1 hd2.1 (by norm_num)) (imul_nx (-207978779/10000000000) (207978779/10000000000) pt53.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-3132081499/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1293286699/10000000000) := sin_encl2 _ (6205/1024) (iadd (-3132081499/10000000000) (-1293286699/10000000000) (imul_py (-277195067/1250000000) (-1103903831/5000000000) pt53.2 hd2.1 (by norm_num)) (imul_px (-914520963/10000000000) (914520963/10000000000) pt53.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (4750078899/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1991800107/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-3132081499/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1293286699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (2375038883/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (7042078473/10000000000) := imul_nn (2375038883/5000000000) (7042078473/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-221471659/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-129328639/2000000000) := imul_px (-221471659/1000000000) (-129328639/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7375038883/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (17042078473/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-221471659/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-129328639/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (13978193454856839283/720000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2365312257504354847/120000000000000000) := imul_nn (13978193454856839283/720000000000000000) (2365312257504354847/120000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (591813/1048576) (903227/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (365/512) (155707/1048576) (by norm_num) hx3
  have hc3r : (3255079273/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1066991087/1250000000) := cos_encl2 _ (365/512) (isub (3255079273/5000000000) (1066991087/1250000000) (imul_nn (7481342209/10000000000) (7564745033/10000000000) pt54.1 hd3.1 (by norm_num)) (imul_px (-971183663/10000000000) (971183663/10000000000) pt54.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5344806999/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7663549331/10000000000) := sin_encl2 _ (365/512) (iadd (5344806999/10000000000) (7663549331/10000000000) (imul_nn (1617031121/2500000000) (3270115923/5000000000) pt54.2 hd3.1 (by norm_num)) (imul_px (-224663497/2000000000) (224663497/2000000000) pt54.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (3255079273/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1066991087/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5344806999/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7663549331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2170051943/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4928222169/10000000000) := imul_nn (2170051943/10000000000) (4928222169/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1781601589/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4424553561/10000000000) := imul_nn (1781601589/10000000000) (4424553561/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16920129709/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10985150321/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-433115001/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1888955183/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (5879505434565687371/240000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (149234587974651967/6000000000000000) := imul_nn (5879505434565687371/240000000000000000) (149234587974651967/6000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (5922377/1048576) (6315447/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11951/2048) (196535/1048576) (by norm_num) hx4
  have hc4r : (4022261883/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9825729821/10000000000) := cos_encl2 _ (11951/2048) (isub (4022261883/5000000000) (9825729821/10000000000) (imul_nn (2213989603/2500000000) (360571807/400000000) pt55.1 hd4.1 (by norm_num)) (imul_nx (-405717323/5000000000) (405717323/5000000000) pt55.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-6018811673/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-512732469/2000000000) := sin_encl2 _ (11951/2048) (iadd (-6018811673/10000000000) (-512732469/2000000000) (imul_py (-2164629443/5000000000) (-1063303783/2500000000) pt55.2 hd4.1 (by norm_num)) (imul_px (-1689552787/10000000000) (1689552787/10000000000) pt55.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4022261883/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9825729821/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-6018811673/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-512732469/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1005564991/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2456433041/5000000000) := imul_nn (1005564991/5000000000) (2456433041/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1504703277/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-8011441/125000000) := imul_px (-1504703277/5000000000) (-8011441/125000000) hp4 hs4 (by norm_num)
  have hS4 : (18931259691/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6720791681/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-688504311/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1568497543/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (13651788852562266883/480000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (346511982547253347/12000000000000000) := imul_nn (13651788852562266883/480000000000000000) (346511982547253347/12000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (3469195/1048576) (3925109/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7221/2048) (227957/1048576) (by norm_num) hx5
  have hc5r : (-10085677529/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8236575519/10000000000) := cos_encl2 _ (7221/2048) (isub (-10085677529/10000000000) (-8236575519/10000000000) (imul_py (-927066251/1000000000) (-4525795269/5000000000) pt56.1 hd5.1 (by norm_num)) (imul_nx (-815015019/10000000000) (815015019/10000000000) pt56.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1152877437/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1644972837/10000000000) := sin_encl2 _ (7221/2048) (iadd (-1152877437/2000000000) (-1644972837/10000000000) (imul_py (-3748975413/10000000000) (-3660384609/10000000000) pt56.2 hd5.1 (by norm_num)) (imul_nx (-503852943/2500000000) (503852943/2500000000) pt56.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-10085677529/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8236575519/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1152877437/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1644972837/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4510453861/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1647314023/10000000000) := imul_px (-4510453861/10000000000) (-1647314023/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2577913319/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-328994351/10000000000) := imul_px (-2577913319/10000000000) (-328994351/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1442080583/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (25235852701/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-3010217437/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (561600147/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (45594903213422548087/1440000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (771531627449983717/24000000000000000) := imul_nn (45594903213422548087/1440000000000000000) (771531627449983717/24000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (259205/1048576) (766843/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (501/1024) (253819/1048576) (by norm_num) hx6
  have hc6r : (7430607897/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9964433757/10000000000) := cos_encl2 _ (501/1024) (isub (7430607897/10000000000) (9964433757/10000000000) (imul_nn (8568222571/10000000000) (8826819083/10000000000) pt57.1 hd6.1 (by norm_num)) (imul_px (-568807337/5000000000) (568807337/5000000000) pt57.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (97015899/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6836334687/10000000000) := sin_encl2 _ (501/1024) (iadd (97015899/400000000) (6836334687/10000000000) (imul_nn (228101157/500000000) (2349854511/5000000000) pt57.2 hd6.1 (by norm_num)) (imul_px (-427325133/2000000000) (427325133/2000000000) pt57.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (7430607897/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9964433757/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (97015899/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (6836334687/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (309608367/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (4067964383/10000000000) := imul_nn (309608367/2500000000) (4067964383/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (202116263/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1395461433/5000000000) := imul_nn (202116263/5000000000) (1395461433/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (7829619649/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7325954271/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1404050587/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5598923601/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-7325954271/5000000000) (0) hM hS6 (by norm_num)
  have e2 := imul_px (-100764030461/10000000000) (50227010471/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (928825101/1250000000) (12203893149/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (-21597067639/2000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (3121545181/250000000) := iadd (-21597067639/2000000000) (3121545181/250000000) (iadd (-115415939003/10000000000) (50227010471/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (276722682233/10000000000) (525759318183/10000000000) hT hS6 (by norm_num)
  have f2 := imul_nx (-2799461801/10000000000) (1404050587/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (606348789/2500000000) (4186384299/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (257169043863/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (131533346207/2500000000) := isub (257169043863/10000000000) (131533346207/2500000000) (isub (273914581059/10000000000) (33034923749/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-127123887/625000000) (0) hM hr6 (by norm_num)
  have u2 := imul_nn (7143406311/10000000000) (10014761551/2000000000) hT hi6 (by norm_num)
  have hY := iadd (5109424119/10000000000) (10014761551/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2188501143/1000000000) (18246515243/2500000000) hT hr6 (by norm_num)
  have v2 := imul_py (-1395461433/10000000000) (0) hM hi6 (by norm_num)
  have hYI := isub (2188501143/1000000000) (14876304481/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1612017013889/5000000000) (-3122828940007/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (179416666667/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-1311525559459/10000000000) (-193370793707/5000000000) hw hr6 (by norm_num)
  have g2 := imul_nn (0) (10014761551/2000000000) hwi hi6 (by norm_num)
  have hZ := iadd (-1311525559459/10000000000) (-336667779659/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (18246515243/2500000000) hwi hr6 (by norm_num)
  have g4 := imul_py (-899803028889/10000000000) (-31558725767/2500000000) hw hi6 (by norm_num)
  have hZI := isub (31558725767/2500000000) (972789089861/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-37809468711/2500000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (117631153797/10000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (110865772601/5000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (105740367739/2000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_zero
  have hdI : (110865772601/5000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (1/2) (1) (2153/120) (856159/2097152) (0) (110865772601/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (2153/120) ≤ t) (h4 : t ≤ (5245/288)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2153/120) ≤ t ∧ t ≤ (5245/288) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (248724313290592857/20000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (363555696204157433/28800000000000000) := imul_nn (248724313290592857/20000000000000000) (363555696204157433/28800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (806471/131072) (831033/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (12793/2048) (12281/131072) (by norm_num) hx2
  have hc2r : (396605901/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (2005518023/2000000000) := cos_encl2 _ (12793/2048) (isub (396605901/400000000) (2005518023/2000000000) (imul_nn (9949435891/10000000000) (9993301749/10000000000) pt58.1 hd2.1 (by norm_num)) (imul_nx (-17144183/5000000000) (17144183/5000000000) pt58.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-130228937/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (571993663/10000000000) := sin_encl2 _ (12793/2048) (iadd (-130228937/1000000000) (571993663/10000000000) (imul_py (-36595103/1000000000) (-364344677/10000000000) pt58.2 hd2.1 (by norm_num)) (imul_px (-46816917/500000000) (46816917/500000000) pt58.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (396605901/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2005518023/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-130228937/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (571993663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (247878629/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (7090578641/10000000000) := imul_nn (247878629/500000000) (7090578641/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-460428931/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (202230347/5000000000) := imul_px (-460428931/5000000000) (202230347/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (747878629/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (17090578641/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-460428931/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (202230347/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (1182656128750217117/60000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1152444290813779951/57600000000000000) := imul_nn (1182656128750217117/60000000000000000) (1152444290813779951/57600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (903211/1048576) (1214421/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (517/512) (155605/1048576) (by norm_num) hx3
  have hc3r : (4005524339/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6577075563/10000000000) := cos_encl2 _ (517/512) (isub (4005524339/10000000000) (6577075563/10000000000) (imul_nn (657751009/1250000000) (532059183/1000000000) pt59.1 hd3.1 (by norm_num)) (imul_px (-1256483733/10000000000) (1256483733/10000000000) pt59.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1896071403/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9256628829/10000000000) := sin_encl2 _ (517/512) (iadd (1896071403/2500000000) (9256628829/10000000000) (imul_nn (334953711/400000000) (4233535833/5000000000) pt59.2 hd3.1 (by norm_num)) (imul_px (-789557163/10000000000) (789557163/10000000000) pt59.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (4005524339/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6577075563/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1896071403/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9256628829/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (667587111/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (759455491/2000000000) := imul_nn (667587111/5000000000) (759455491/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2528094149/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2672159353/5000000000) := imul_nn (2528094149/10000000000) (2672159353/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8146373401/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (652745503/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1607236287/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (28743897/50000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (497448626581519429/20000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (72711139240784911/2880000000000000) := imul_nn (497448626581519429/20000000000000000) (72711139240784911/2880000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (6315101/1048576) (6708131/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (6359/1024) (196515/1048576) (by norm_num) hx4
  have hc4r : (9660950391/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2527577771/2500000000) := cos_encl2 _ (6359/1024) (isub (9660950391/10000000000) (2527577771/2500000000) (imul_nn (9798058539/10000000000) (1246650367/1250000000) pt60.1 hd4.1 (by norm_num)) (imul_nx (-34277037/2500000000) (34277037/2500000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-104027221/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1150349307/10000000000) := sin_encl2 _ (6359/1024) (iadd (-104027221/400000000) (1150349307/10000000000) (imul_py (-365794757/5000000000) (-89842713/1250000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-1869091011/10000000000) (1869091011/10000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9660950391/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2527577771/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-104027221/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1150349307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1207618223/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1263789187/2500000000) := imul_nn (1207618223/5000000000) (1263789187/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-1300340573/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (575174791/10000000000) := imul_px (-1300340573/10000000000) (575174791/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1169248953/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6485753211/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (153447857/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6323954191/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (1155039941822869517/40000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (168830037014430451/5760000000000000) := imul_nn (1155039941822869517/40000000000000000) (168830037014430451/5760000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (3924677/1048576) (4380987/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (8111/2048) (228155/1048576) (by norm_num) hx5
  have hc5r : (-1052467149/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2539853483/5000000000) := cos_encl2 _ (8111/2048) (isub (-1052467149/1250000000) (-2539853483/5000000000) (imul_py (-1707641947/2500000000) (-666887637/1000000000) pt61.1 hd5.1 (by norm_num)) (imul_nx (-397292351/2500000000) (397292351/2500000000) pt61.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2197471427/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282226483/500000000) := sin_encl2 _ (8111/2048) (iadd (-2197471427/2500000000) (-282226483/500000000) (imul_py (-1460730553/2000000000) (-7130762603/10000000000) pt61.2 hd5.1 (by norm_num)) (imul_nx (-1486232943/10000000000) (1486232943/10000000000) pt61.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1052467149/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2539853483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2197471427/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-282226483/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-941355601/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1015940727/10000000000) := imul_px (-941355601/2500000000) (-1015940727/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-3930957917/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1128905191/10000000000) := imul_px (-3930957917/10000000000) (-1128905191/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3735640211/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (24927072117/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-3624062203/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (5195049/10000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (3857658137245991513/120000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (375911136644232661/11520000000000000) := imul_nn (3857658137245991513/120000000000000000) (375911136644232661/11520000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (47909/65536) (79643/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (1993/2048) (15867/65536) (by norm_num) hx6
  have hc6r : (3460671853/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7628463259/10000000000) := cos_encl2 _ (1993/2048) (isub (3460671853/10000000000) (7628463259/10000000000) (imul_nn (1092421299/2000000000) (5627028617/10000000000) pt62.1 hd6.1 (by norm_num)) (imul_px (-1000717321/5000000000) (1000717321/5000000000) pt62.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (3330970389/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9628959027/10000000000) := sin_encl2 _ (1993/2048) (iadd (3330970389/5000000000) (9628959027/10000000000) (imul_nn (8024307463/10000000000) (4133296171/5000000000) pt62.2 hd6.1 (by norm_num)) (imul_px (-272473337/2000000000) (272473337/2000000000) pt62.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3460671853/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7628463259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (3330970389/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9628959027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (144194523/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (778577027/2500000000) := imul_nn (144194523/2500000000) (778577027/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (277580601/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3931007353/10000000000) := imul_nn (277580601/2500000000) (3931007353/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1939917367/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1121655209/400000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2513739799/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (9126056353/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7r : (4189544550914077987/120000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (170104978863329833/4800000000000000) := imul_nn (4189544550914077987/120000000000000000) (170104978863329833/4800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 5 (916695/262144) (1054505/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1925/512) (68905/262144) (by norm_num) hx7
  have hc7r : (-2418184111/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1586128033/2500000000) := cos_encl2 _ (1925/512) (isub (-2418184111/2500000000) (-1586128033/2500000000) (imul_py (-254668333/312500000) (-49174137/62500000) pt63.1 hd7.1 (by norm_num)) (imul_nx (-380837447/2500000000) (380837447/2500000000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-7751516/9765625) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-345318431/1000000000) := sin_encl2 _ (1925/512) (iadd (-7751516/9765625) (-345318431/1000000000) (imul_py (-1448868031/2500000000) (-559526457/1000000000) pt63.2 hd7.1 (by norm_num)) (imul_nx (-107104013/500000000) (107104013/500000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2418184111/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1586128033/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-7751516/9765625) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-345318431/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-731190423/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-181271613/2000000000) := imul_px (-731190423/2000000000) (-181271613/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1500056969/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-493311603/10000000000) := imul_px (-1500056969/5000000000) (-493311603/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11863386821/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (339187777/125000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5513853737/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (34530979/40000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-339187777/250000000) (0) hM hS7 (by norm_num)
  have e2 := imul_px (-100417232121/10000000000) (78608934399/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (-5118332961/2000000000) (-1268901291/2000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (-69788204003/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (150873362343/10000000000) := iadd (-69788204003/5000000000) (150873362343/10000000000) (iadd (-113984743201/10000000000) (78608934399/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5321223297/250000000) (123544436831/2500000000) hT hS7 (by norm_num)
  have f2 := imul_nx (-34530979/80000000) (2756926869/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (-10500398783/5000000000) (-3453181221/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (26693148279/1250000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (103898983453/2000000000) := isub (26693148279/1250000000) (103898983453/2000000000) (isub (210092005011/10000000000) (498494119699/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (913988029/5000000000) hM hr7 (by norm_num)
  have u2 := imul_px (-13659372921/2500000000) (-8850832343/10000000000) hT hi7 (by norm_num)
  have hY := iadd (-13659372921/2500000000) (-1404571257/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-66581489039/10000000000) (-8130787141/5000000000) hT hr7 (by norm_num)
  have v2 := imul_nx (0) (1500056969/10000000000) hM hi7 (by norm_num)
  have hYI := isub (-8510193251/1250000000) (-8130787141/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1660849307967/5000000000) (-3219034027777/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (45529513889/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (145879872629/5000000000) (18974954813/156250000) hw hr7 (by norm_num)
  have g2 := imul_px (-13659372921/2500000000) (0) hwi hi7 (by norm_num)
  have hZ := iadd (118561126787/5000000000) (18974954813/156250000) g1 g2 (by norm_num)
  have g3 := imul_px (-66581489039/10000000000) (0) hwi hr7 (by norm_num)
  have g4 := imul_nx (31759736727/2000000000) (19930948631/200000000) hw hi7 (by norm_num)
  have hZI := isub (-1063128920589/10000000000) (-31759736727/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-133242095893/10000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (96324608307/5000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (209019676699/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (2206580919/40000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_zero
  have hdI : (209019676699/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (1/2) (1) (5245/288) (3170597/8388608) (0) (209019676699/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (5245/288) ≤ t) (h4 : t ≤ (13307/720)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (5245/288) ≤ t ∧ t ≤ (13307/720) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (40395077355911427/3200000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4611854765861509019/360000000000000000) := imul_nn (40395077355911427/3200000000000000) (4611854765861509019/360000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (29931/524288) (128277/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (309/2048) (49173/524288) (by norm_num) hx2
  have hc2r : (9701937219/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5013683331/5000000000) := cos_encl2 _ (309/2048) (isub (9701937219/10000000000) (5013683331/5000000000) (imul_nn (9842910341/10000000000) (494319677/500000000) pt64.1 hd2.1 (by norm_num)) (imul_px (-70486561/5000000000) (70486561/5000000000) pt64.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (56921479/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1215158253/5000000000) := sin_encl2 _ (309/2048) (iadd (56921479/1000000000) (1215158253/5000000000) (imul_nn (748230089/5000000000) (751535559/5000000000) pt64.2 hd2.1 (by norm_num)) (imul_px (-231811347/2500000000) (231811347/2500000000) pt64.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (9701937219/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (5013683331/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (56921479/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1215158253/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (1212741863/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1772605159/2500000000) := imul_nn (1212741863/2500000000) (1772605159/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (284607327/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1718493687/10000000000) := imul_nn (284607327/10000000000) (1718493687/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3712741863/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4272605159/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (284607327/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1718493687/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (576222145405934861/28800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (14619233725318369693/720000000000000000) := imul_nn (576222145405934861/28800000000000000) (14619233725318369693/720000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (1214413/1048576) (1525811/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (669/512) (155699/1048576) (by norm_num) hx3
  have hc3r : (574401931/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (31596093/78125000) := cos_encl2 _ (669/512) (isub (574401931/5000000000) (31596093/78125000) (imul_nn (103286411/400000000) (2610943491/10000000000) pt65.1 hd3.1 (by norm_num)) (imul_px (-1433356413/10000000000) (1433356413/10000000000) pt65.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (9159027171/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10040821779/10000000000) := sin_encl2 _ (669/512) (iadd (9159027171/10000000000) (10040821779/10000000000) (imul_nn (1909343217/2000000000) (1930626573/2000000000) pt65.2 hd3.1 (by norm_num)) (imul_px (-193844457/5000000000) (193844457/5000000000) pt65.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (574401931/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (31596093/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (9159027171/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (10040821779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (19146723/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (29187229/125000000) := imul_nn (19146723/500000000) (29187229/125000000) hp3 hc3 (by norm_num)
  have hi3 : (3053007783/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5797072849/10000000000) := imul_nn (3053007783/10000000000) (5797072849/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1904237739/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4856349739/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (333761511/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (939445817/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (242370464135631157/9600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (922370953171710973/36000000000000000) := imul_nn (242370464135631157/9600000000000000) (922370953171710973/36000000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (59695/524288) (256209/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (617/2048) (98257/524288) (by norm_num) hx4
  have hc4r : (44128969/50000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5052856731/5000000000) := cos_encl2 _ (617/2048) (isub (44128969/50000000) (5052856731/5000000000) (imul_nn (9381901789/10000000000) (9549605473/10000000000) pt66.1 hd4.1 (by norm_num)) (imul_px (-556107989/10000000000) (556107989/10000000000) pt66.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (112552283/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4757022927/10000000000) := sin_encl2 _ (617/2048) (iadd (112552283/1000000000) (4757022927/10000000000) (imul_nn (2915217779/10000000000) (1483663989/5000000000) pt66.2 hd4.1 (by norm_num)) (imul_px (-1789694949/10000000000) (1789694949/10000000000) pt66.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (44128969/50000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5052856731/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (112552283/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4757022927/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2206447397/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (315803621/625000000) := imul_nn (2206447397/10000000000) (315803621/625000000) hp4 hc4 (by norm_num)
  have hi4 : (281380573/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2378512031/10000000000) := imul_nn (281380573/10000000000) (2378512031/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17440349309/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6119564223/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3618995683/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (9894078567/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (562766790047464061/19200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2141679030077241193/72000000000000000) := imul_nn (562766790047464061/19200000000000000) (2141679030077241193/72000000000000000) hT hL5 (by norm_num)
  have hx5 := ared 4 (2190489/524288) (2418535/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (4501/1024) (114023/524288) (by norm_num) hx5
  have hc5r : (-2591290711/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-975817421/10000000000) := cos_encl2 _ (4501/1024) (isub (-2591290711/5000000000) (-975817421/10000000000) (imul_py (-194752831/625000000) (-3042353547/10000000000) pt67.1 hd5.1 (by norm_num)) (imul_nx (-1033268063/5000000000) (1033268063/5000000000) pt67.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-127247517/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8599719437/10000000000) := sin_encl2 _ (4501/1024) (iadd (-127247517/125000000) (-8599719437/10000000000) (imul_py (-4751059401/5000000000) (-1855480399/2000000000) pt67.2 hd5.1 (by norm_num)) (imul_nx (-338841279/5000000000) (338841279/5000000000) pt67.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2591290711/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-975817421/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-127247517/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8599719437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2317721771/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-48790839/2500000000) := imul_px (-2317721771/10000000000) (-48790839/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-2276273667/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1719942759/10000000000) := imul_px (-2276273667/5000000000) (-1719942759/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (7561313769/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (758846673/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-933551651/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (15965109/19531250) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (1879555683219249929/57600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4768588651405914223/144000000000000000) := imul_nn (1879555683219249929/57600000000000000) (4768588651405914223/144000000000000000) hT hL6 (by norm_num)
  have hx6 := ared 5 (19903/16384) (27841/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (373/256) (3969/16384) (by norm_num) hx6
  have hc6r : (-260987319/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3542024103/10000000000) := cos_encl2 _ (373/256) (isub (-260987319/2000000000) (3542024103/10000000000) (imul_nn (550944579/5000000000) (22703967/200000000) pt68.1 hd6.1 (by norm_num)) (imul_px (-2406825753/10000000000) (2406825753/10000000000) pt68.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (2342208039/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (31907367/31250000) := sin_encl2 _ (373/256) (iadd (2342208039/2500000000) (31907367/31250000) (imul_nn (4821916147/5000000000) (4967678651/5000000000) pt68.2 hd6.1 (by norm_num)) (imul_px (-137500069/5000000000) (137500069/5000000000) pt68.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-260987319/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3542024103/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (2342208039/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (31907367/31250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-53273831/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (9037661/62500000) := imul_px (-53273831/1000000000) (9037661/62500000) hp6 hc6 (by norm_num)
  have hi6 : (195183817/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4168362339/10000000000) := imul_nn (195183817/1250000000) (4168362339/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3647472307/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (402017489/156250000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (125583777/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (12342498147/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7r : (2041259746358043571/57600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2157852196124242219/60000000000000000) := imul_nn (2041259746358043571/57600000000000000) (2157852196124242219/60000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 5 (4218009/1048576) (4769639/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (8777/2048) (275815/1048576) (by norm_num) hx7
  have hc7r : (-3266786851/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1601425059/10000000000) := cos_encl2 _ (8777/2048) (isub (-3266786851/5000000000) (-1601425059/10000000000) (imul_py (-4139094143/10000000000) (-1997952309/5000000000) pt69.1 hd7.1 (by norm_num)) (imul_nx (-2394479559/10000000000) (2394479559/10000000000) pt69.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-10191918473/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6015253/7812500) := sin_encl2 _ (8777/2048) (iadd (-10191918473/10000000000) (-6015253/7812500) (imul_py (-1820636149/2000000000) (-137316587/156250000) pt69.2 hd7.1 (by norm_num)) (imul_nx (-17011527/156250000) (17011527/156250000) pt69.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3266786851/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1601425059/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-10191918473/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6015253/7812500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-98778387/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-228774803/10000000000) := imul_px (-98778387/400000000) (-228774803/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3852184551/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1099930993/10000000000) := imul_px (-3852184551/10000000000) (-1099930993/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12120429553/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (25500344493/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1612132833/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5621283577/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-12750172247/10000000000) (0) hM hS7 (by norm_num)
  have e2 := imul_px (-29795349457/5000000000) (103892250777/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (-691448709/400000000) (-1601423621/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (-44813544443/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (206183077933/10000000000) := iadd (-44813544443/5000000000) (206183077933/10000000000) (iadd (-72340871161/10000000000) (103892250777/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (220734906269/10000000000) (235647975117/5000000000) hT hS7 (by norm_num)
  have f2 := imul_nx (-5621283577/10000000000) (1612132833/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (-26965291857/10000000000) (-7699516951/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (226822290387/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (125970631417/2500000000) := isub (226822290387/10000000000) (125970631417/2500000000) (isub (54780693359/2500000000) (476917233811/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (617364919/5000000000) hM hr7 (by norm_num)
  have u2 := imul_px (-35597930431/5000000000) (-20031729369/10000000000) hT hi7 (by norm_num)
  have hY := iadd (-35597930431/5000000000) (-18796999531/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-22820208261/5000000000) (-1041600557/2500000000) hT hr7 (by norm_num)
  have v2 := imul_nx (0) (481523069/2500000000) hM hi7 (by norm_num)
  have hYI := isub (-23783254399/5000000000) (-1041600557/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-855205676119/2500000000) (-3316698615933/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (36963888889/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (75877707247/10000000000) (844758372403/10000000000) hw hr7 (by norm_num)
  have g2 := imul_px (-35597930431/5000000000) (0) hwi hi7 (by norm_num)
  have hZ := iadd (936369277/2000000000) (844758372403/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-22820208261/5000000000) (0) hwi hr7 (by norm_num)
  have g4 := imul_nx (36481396021/1000000000) (131776403739/1000000000) hw hi7 (by norm_num)
  have hZI := isub (-170425556739/1250000000) (-36481396021/1000000000) g3 g4 (by norm_num)
  have hPR2 : (-16034570571/2000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (50367531131/2000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (212674486097/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (130830689183/2500000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_zero
  have hdI : (212674486097/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (1/2) (1) (13307/720) (3170597/8388608) (0) (212674486097/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

end RB2_H1_c9
end EM

#print axioms EM.RB2_H1_c9.tile0
#print axioms EM.RB2_H1_c9.tile1
#print axioms EM.RB2_H1_c9.tile2
#print axioms EM.RB2_H1_c9.tile3
#print axioms EM.RB2_H1_c9.tile4
#print axioms EM.RB2_H1_c9.tile5
#print axioms EM.RB2_H1_c9.tile6
#print axioms EM.RB2_H1_c9.tile7
