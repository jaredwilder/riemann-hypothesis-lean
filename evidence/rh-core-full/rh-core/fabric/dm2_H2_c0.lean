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
namespace RB2_H2_c0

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

theorem logb15 : (2708050201101271/1000000000000000) ≤ Real.log (((15:ℕ)):ℝ) ∧ Real.log (((15:ℕ)):ℝ) ≤ (10578321098059/3906250000000) :=
  log_next 14 (by norm_num) 40 (32988216620179/12500000000000) (329882166202019/125000000000000) (2708050201101271/1000000000000000) (10578321098059/3906250000000) logb14.1 logb14.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb16 : (1386294361119421/500000000000000) ≤ Real.log (((16:ℕ)):ℝ) ∧ Real.log (((16:ℕ)):ℝ) ≤ (693147180560169/250000000000000) :=
  log_next 15 (by norm_num) 40 (2708050201101271/1000000000000000) (10578321098059/3906250000000) (1386294361119421/500000000000000) (693147180560169/250000000000000) logb15.1 logb15.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb17 : (708303336013819/250000000000000) ≤ Real.log (((17:ℕ)):ℝ) ∧ Real.log (((17:ℕ)):ℝ) ≤ (2833213344057111/1000000000000000) :=
  log_next 16 (by norm_num) 40 (1386294361119421/500000000000000) (693147180560169/250000000000000) (708303336013819/250000000000000) (2833213344057111/1000000000000000) logb16.1 logb16.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb18 : (361296469736903/125000000000000) ≤ Real.log (((18:ℕ)):ℝ) ∧ Real.log (((18:ℕ)):ℝ) ≤ (144518587894853/50000000000000) :=
  log_next 17 (by norm_num) 40 (708303336013819/250000000000000) (2833213344057111/1000000000000000) (361296469736903/125000000000000) (144518587894853/50000000000000) logb17.1 logb17.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb19 : (2944438979165499/1000000000000000) ≤ Real.log (((19:ℕ)):ℝ) ∧ Real.log (((19:ℕ)):ℝ) ≤ (368054872395917/125000000000000) :=
  log_next 18 (by norm_num) 40 (361296469736903/125000000000000) (144518587894853/50000000000000) (2944438979165499/1000000000000000) (368054872395917/125000000000000) logb18.1 logb18.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb20 : (2995732273553049/1000000000000000) ≤ Real.log (((20:ℕ)):ℝ) ∧ Real.log (((20:ℕ)):ℝ) ≤ (2995732273554887/1000000000000000) :=
  log_next 19 (by norm_num) 40 (2944438979165499/1000000000000000) (368054872395917/125000000000000) (2995732273553049/1000000000000000) (2995732273554887/1000000000000000) logb19.1 logb19.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-7093521611/10000000000) ≤ Real.cos (151/64) ∧ Real.cos (151/64) ≤ (-709352161/1000000000)) ∧ ((1409708497/2000000000) ≤ Real.sin (151/64) ∧ Real.sin (151/64) ≤ (3524271243/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((945982639/10000000000) ≤ Real.cos (9845/2048) ∧ Real.cos (9845/2048) ≤ (11824783/125000000)) ∧ ((-995515529/1000000000) ≤ Real.sin (9845/2048) ∧ Real.sin (9845/2048) ≤ (-9955155289/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((63609767/10000000000) ≤ Real.cos (151/32) ∧ Real.cos (151/32) ≤ (7951221/1250000000)) ∧ ((-1249974711/1250000000) ≤ Real.sin (151/32) ∧ Real.sin (151/32) ≤ (-9999797687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2487726609/2500000000) ≤ Real.cos (6637/2048) ∧ Real.cos (6637/2048) ≤ (-1990181287/2000000000)) ∧ ((-6185483/62500000) ≤ Real.sin (6637/2048) ∧ Real.sin (6637/2048) ≤ (-989677279/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1585565499/2500000000) ≤ Real.cos (905/1024) ∧ Real.cos (905/1024) ≤ (6342261997/10000000000)) ∧ ((3865737729/5000000000) ≤ Real.sin (905/1024) ∧ Real.sin (905/1024) ≤ (7731475459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 33 64 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 32 64 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4875347577/10000000000) ≤ Real.cos (269/64) ∧ Real.cos (269/64) ≤ (-609418447/1250000000)) ∧ ((-8731035793/10000000000) ≤ Real.sin (269/64) ∧ Real.sin (269/64) ≤ (-545689737/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 33 64 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 32 64 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((1399983823/2000000000) ≤ Real.cos (1629/2048) ∧ Real.cos (1629/2048) ≤ (1749979779/2500000000)) ∧ ((714150771/1000000000) ≤ Real.sin (1629/2048) ∧ Real.sin (1629/2048) ≤ (7141507711/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 33 64 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 32 64 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-4910068087/5000000000) ≤ Real.cos (6823/2048) ∧ Real.cos (6823/2048) ≤ (-9820136173/10000000000)) ∧ ((-1888101041/10000000000) ≤ Real.sin (6823/2048) ∧ Real.sin (6823/2048) ≤ (-23601263/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 33 64 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 32 64 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((7756275219/10000000000) ≤ Real.cos (11469/2048) ∧ Real.cos (11469/2048) ≤ (387813761/500000000)) ∧ ((-6311908961/10000000000) ≤ Real.sin (11469/2048) ∧ Real.sin (11469/2048) ≤ (-39449431/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 33 64 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 32 64 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((2002917557/10000000000) ≤ Real.cos (701/512) ∧ Real.cos (701/512) ≤ (1001458779/5000000000)) ∧ ((4898681487/5000000000) ≤ Real.sin (701/512) ∧ Real.sin (701/512) ≤ (391894519/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 33 64 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 32 64 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4974230289/5000000000) ≤ Real.cos (3321/1024) ∧ Real.cos (3321/1024) ≤ (-9948460577/10000000000)) ∧ ((-7921629/78125000) ≤ Real.sin (3321/1024) ∧ Real.sin (3321/1024) ≤ (-1013968511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 33 64 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 32 64 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((1258362029/5000000000) ≤ Real.cos (2543/512) ∧ Real.cos (2543/512) ≤ (2516724059/10000000000)) ∧ ((-483906241/500000000) ≤ Real.sin (2543/512) ∧ Real.sin (2543/512) ≤ (-9678124819/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 33 64 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 32 64 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((2403123783/2500000000) ≤ Real.cos (143/512) ∧ Real.cos (143/512) ≤ (9612495133/10000000000)) ∧ ((1378399191/5000000000) ≤ Real.sin (143/512) ∧ Real.sin (143/512) ≤ (2756798383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 33 64 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 32 64 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-385280547/2000000000) ≤ Real.cos (1807/1024) ∧ Real.cos (1807/1024) ≤ (-963201367/5000000000)) ∧ ((1226586807/1250000000) ≤ Real.sin (1807/1024) ∧ Real.sin (1807/1024) ≤ (9812694457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 33 64 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 32 64 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-4999564901/5000000000) ≤ Real.cos (6461/2048) ∧ Real.cos (6461/2048) ≤ (-9999129801/10000000000)) ∧ ((-329803/25000000) ≤ Real.sin (6461/2048) ∧ Real.sin (6461/2048) ≤ (-131921199/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 33 64 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 32 64 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-1248778943/5000000000) ≤ Real.cos (4567/1024) ∧ Real.cos (4567/1024) ≤ (-499511577/2000000000)) ∧ ((-9683088589/10000000000) ≤ Real.sin (4567/1024) ∧ Real.sin (4567/1024) ≤ (-2420772147/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 33 64 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 32 64 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((1659354171/2000000000) ≤ Real.cos (11655/2048) ∧ Real.cos (11655/2048) ≤ (1037096357/1250000000)) ∧ ((-111648723/200000000) ≤ Real.sin (11655/2048) ∧ Real.sin (11655/2048) ≤ (-5582436149/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 33 64 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 32 64 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 34 64 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 33 64 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 34 64 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 33 64 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 34 64 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 33 64 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 34 64 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 33 64 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 34 64 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 33 64 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 34 64 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 33 64 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 34 64 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 33 64 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 34 64 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 33 64 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 34 64 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 33 64 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 34 64 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 33 64 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((-720617099/1000000000) ≤ Real.cos (4865/2048) ∧ Real.cos (4865/2048) ≤ (-7206170989/10000000000)) ∧ ((1733333127/2500000000) ≤ Real.sin (4865/2048) ∧ Real.sin (4865/2048) ≤ (6933332509/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((1203265661/10000000000) ≤ Real.cos (4949/1024) ∧ Real.cos (4949/1024) ≤ (601632831/5000000000)) ∧ ((-9927343641/10000000000) ≤ Real.sin (4949/1024) ∧ Real.sin (4949/1024) ≤ (-248183591/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((195329599/5000000000) ≤ Real.cos (9731/2048) ∧ Real.cos (9731/2048) ≤ (390659199/10000000000)) ∧ ((-2498091589/2500000000) ≤ Real.sin (9731/2048) ∧ Real.sin (9731/2048) ≤ (-1998473271/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-619167079/625000000) ≤ Real.cos (3357/1024) ∧ Real.cos (3357/1024) ≤ (-9906673263/10000000000)) ∧ ((-1363020489/10000000000) ≤ Real.sin (3357/1024) ∧ Real.sin (3357/1024) ≤ (-170377561/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((1504001489/2500000000) ≤ Real.cos (1895/2048) ∧ Real.cos (1895/2048) ≤ (6016005957/10000000000)) ∧ ((1996992619/2500000000) ≤ Real.sin (1895/2048) ∧ Real.sin (1895/2048) ≤ (7987970477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-894796061/2000000000) ≤ Real.cos (8701/2048) ∧ Real.cos (8701/2048) ≤ (-279623769/625000000)) ∧ ((-4471674749/5000000000) ≤ Real.sin (8701/2048) ∧ Real.sin (8701/2048) ≤ (-8943349497/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((265866291/400000000) ≤ Real.cos (27/32) ∧ Real.cos (27/32) ≤ (1661664319/2500000000)) ∧ ((7471408639/10000000000) ≤ Real.sin (27/32) ∧ Real.sin (27/32) ≤ (2918519/3906250)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((-2427618229/2500000000) ≤ Real.cos (433/128) ∧ Real.cos (433/128) ≤ (-1942094583/2000000000)) ∧ ((-95554933/400000000) ≤ Real.sin (433/128) ∧ Real.sin (433/128) ≤ (-597218331/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((8083945573/10000000000) ≤ Real.cos (11579/2048) ∧ Real.cos (11579/2048) ≤ (4041972787/5000000000)) ∧ ((-5886410109/10000000000) ≤ Real.sin (11579/2048) ∧ Real.sin (11579/2048) ≤ (-1471602527/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((1449904871/10000000000) ≤ Real.cos (2919/2048) ∧ Real.cos (2919/2048) ≤ (181238109/1250000000)) ∧ ((989433049/1000000000) ≤ Real.sin (2919/2048) ∧ Real.sin (2919/2048) ≤ (9894330491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-1234098389/1250000000) ≤ Real.cos (6761/2048) ∧ Real.cos (6761/2048) ≤ (-9872787111/10000000000)) ∧ ((-49687251/312500000) ≤ Real.sin (6761/2048) ∧ Real.sin (6761/2048) ≤ (-1589992031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((1544223963/5000000000) ≤ Real.cos (5147/1024) ∧ Real.cos (5147/1024) ≤ (3088447927/10000000000)) ∧ ((-2377781127/2500000000) ≤ Real.sin (5147/1024) ∧ Real.sin (5147/1024) ≤ (-9511124507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((9424807847/10000000000) ≤ Real.cos (349/1024) ∧ Real.cos (349/1024) ≤ (1178100981/1250000000)) ∧ ((835650833/2500000000) ≤ Real.sin (349/1024) ∧ Real.sin (349/1024) ≤ (3342603333/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-2544980943/10000000000) ≤ Real.cos (117/64) ∧ Real.cos (117/64) ≤ (-1272490471/5000000000)) ∧ ((4835366377/5000000000) ≤ Real.sin (117/64) ∧ Real.sin (117/64) ≤ (1934146551/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-398794837/400000000) ≤ Real.cos (6593/2048) ∧ Real.cos (6593/2048) ≤ (-2492467731/2500000000)) ∧ ((-775676323/10000000000) ≤ Real.sin (6593/2048) ∧ Real.sin (6593/2048) ≤ (-387838161/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-924753973/5000000000) ≤ Real.cos (4635/1024) ∧ Real.cos (4635/1024) ≤ (-369901589/2000000000)) ∧ ((-9827477823/10000000000) ≤ Real.sin (4635/1024) ∧ Real.sin (4635/1024) ≤ (-4913738911/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 35 64 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 34 64 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 35 64 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 34 64 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 35 64 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 34 64 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 35 64 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 34 64 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 35 64 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 34 64 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 35 64 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 34 64 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 35 64 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 34 64 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 35 64 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 34 64 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 35 64 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 34 64 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 35 64 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 34 64 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 35 64 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 34 64 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 35 64 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 34 64 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 35 64 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 34 64 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 35 64 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 34 64 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (35/64) 35 64 (3683125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 34 64 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 36 64 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 35 64 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 36 64 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 35 64 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 36 64 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 35 64 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 36 64 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 35 64 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 36 64 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 35 64 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 36 64 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 35 64 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 36 64 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 35 64 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 36 64 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 35 64 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 36 64 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 35 64 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 36 64 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 35 64 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 36 64 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 35 64 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 18 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 17 32 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 18 32 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 17 32 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 18 32 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 17 32 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 18 32 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 17 32 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 18 32 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 17 32 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 18 32 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 17 32 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 18 32 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 17 32 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 18 32 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 17 32 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 18 32 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 17 32 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (9/16) 18 32 (1704363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((17:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (465537/2097152) :=
  rpow_hi 17 (by norm_num) (17/32) 17 32 (465537/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt191 : ((8653818129/10000000000) ≤ Real.cos (11793/2048) ∧ Real.cos (11793/2048) ≤ (865381813/1000000000)) ∧ ((-5011130789/10000000000) ≤ Real.sin (11793/2048) ∧ Real.sin (11793/2048) ≤ (-1252782697/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp192 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 18 (by norm_num) (9/16) 18 32 (3300873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((18:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1806453/8388608) :=
  rpow_hi 18 (by norm_num) (17/32) 17 32 (1806453/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt194 : ((400861177/500000000) ≤ Real.cos (41/64) ∧ Real.cos (41/64) ≤ (8017223541/10000000000)) ∧ ((1195393269/2000000000) ≤ Real.sin (41/64) ∧ Real.sin (41/64) ≤ (2988483173/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp195 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 19 (by norm_num) (9/16) 18 32 (3201995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((19:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (219413/1048576) :=
  rpow_hi 19 (by norm_num) (17/32) 17 32 (219413/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt197 : ((-1748817879/10000000000) ≤ Real.cos (3577/2048) ∧ Real.cos (3577/2048) ≤ (-874408939/5000000000)) ∧ ((4922947187/5000000000) ≤ Real.sin (3577/2048) ∧ Real.sin (3577/2048) ≤ (15753431/16000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp198 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 20 (by norm_num) (9/16) 18 32 (1555465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((20:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3416237/16777216) :=
  rpow_hi 20 (by norm_num) (17/32) 17 32 (3416237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt200 : ((-914618677/1250000000) ≤ Real.cos (2449/1024) ∧ Real.cos (2449/1024) ≤ (-1463389883/2000000000)) ∧ ((3408161207/5000000000) ≤ Real.sin (2449/1024) ∧ Real.sin (2449/1024) ≤ (1363264483/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt201 : ((363728049/2500000000) ≤ Real.cos (4975/1024) ∧ Real.cos (4975/1024) ≤ (1454912197/10000000000)) ∧ ((-9893595429/10000000000) ≤ Real.sin (4975/1024) ∧ Real.sin (4975/1024) ≤ (-2473398857/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt202 : ((356210119/5000000000) ≤ Real.cos (9797/2048) ∧ Real.cos (9797/2048) ≤ (712420239/10000000000)) ∧ ((-9974590589/10000000000) ≤ Real.sin (9797/2048) ∧ Real.sin (9797/2048) ≤ (-2493647647/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt203 : ((-9848437829/10000000000) ≤ Real.cos (6791/2048) ∧ Real.cos (6791/2048) ≤ (-2462109457/2500000000)) ∧ ((-86721859/500000000) ≤ Real.sin (6791/2048) ∧ Real.sin (6791/2048) ≤ (-1734437179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt204 : ((5675368809/10000000000) ≤ Real.cos (1981/2048) ∧ Real.cos (1981/2048) ≤ (567536881/1000000000)) ∧ ((4116739877/5000000000) ≤ Real.sin (1981/2048) ∧ Real.sin (1981/2048) ≤ (1646695951/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt205 : ((-2031694451/5000000000) ≤ Real.cos (4397/1024) ∧ Real.cos (4397/1024) ≤ (-4063388901/10000000000)) ∧ ((-182744489/200000000) ≤ Real.sin (4397/1024) ∧ Real.sin (4397/1024) ≤ (-9137224449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt206 : ((6277866947/10000000000) ≤ Real.cos (1827/2048) ∧ Real.cos (1827/2048) ≤ (1569466737/2500000000)) ∧ ((486490889/625000000) ≤ Real.sin (1827/2048) ∧ Real.sin (1827/2048) ≤ (311354169/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt207 : ((-9575290641/10000000000) ≤ Real.cos (7033/2048) ∧ Real.cos (7033/2048) ≤ (-119691133/125000000)) ∧ ((-720841919/2500000000) ≤ Real.sin (7033/2048) ∧ Real.sin (7033/2048) ≤ (-115334707/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt208 : ((8388300443/10000000000) ≤ Real.cos (11689/2048) ∧ Real.cos (11689/2048) ≤ (2097075111/2500000000)) ∧ ((-2721966921/5000000000) ≤ Real.sin (11689/2048) ∧ Real.sin (11689/2048) ≤ (-5443933841/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt209 : ((55770107/625000000) ≤ Real.cos (1517/1024) ∧ Real.cos (1517/1024) ≤ (892321713/10000000000)) ∧ ((9960108531/10000000000) ≤ Real.sin (1517/1024) ∧ Real.sin (1517/1024) ≤ (2490027133/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt210 : ((-976484391/1000000000) ≤ Real.cos (6879/2048) ∧ Real.cos (6879/2048) ≤ (-9764843909/10000000000)) ∧ ((-17247049/80000000) ≤ Real.sin (6879/2048) ∧ Real.sin (6879/2048) ≤ (-538970281/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt211 : ((3653760951/10000000000) ≤ Real.cos (10417/2048) ∧ Real.cos (10417/2048) ≤ (456720119/1250000000)) ∧ ((-9308599837/10000000000) ≤ Real.sin (10417/2048) ∧ Real.sin (10417/2048) ≤ (-2327149959/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt212 : ((4600728829/5000000000) ≤ Real.cos (103/256) ∧ Real.cos (103/256) ≤ (9201457659/10000000000)) ∧ ((1957880037/5000000000) ≤ Real.sin (103/256) ∧ Real.sin (103/256) ≤ (156630403/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt213 : ((-3148674093/10000000000) ≤ Real.cos (3873/2048) ∧ Real.cos (3873/2048) ≤ (-787168523/2500000000)) ∧ ((9491356671/10000000000) ≤ Real.sin (3873/2048) ∧ Real.sin (3873/2048) ≤ (9268903/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt214 : ((-9898516803/10000000000) ≤ Real.cos (3363/1024) ∧ Real.cos (3363/1024) ≤ (-4949258401/5000000000)) ∧ ((-177630459/1250000000) ≤ Real.sin (3363/1024) ∧ Real.sin (3363/1024) ≤ (-1421043671/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (495/23) ≤ t) (h4 : t ≤ (2029719/94208)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (495/23) ≤ t ∧ t ≤ (2029719/94208) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (34310785437671193/2300000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (703447001090377712823/47104000000000000000) := imul_nn (34310785437671193/2300000000000000) (703447001090377712823/47104000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2465417/1048576) (2482551/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (151/64) (8567/1048576) (by norm_num) hx2
  have hc2r : (-1430221821/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3517848683/5000000000) := cos_encl2 _ (151/64) (isub (-1430221821/2000000000) (-3517848683/5000000000) (imul_py (-7093521611/10000000000) (-354664243/500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-28793747/5000000000) (28793747/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (6990352257/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1421299493/2000000000) := sin_encl2 _ (151/64) (iadd (6990352257/10000000000) (1421299493/2000000000) (imul_nn (1762076809/2500000000) (3524271243/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-57954979/10000000000) (57954979/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1430221821/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3517848683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (6990352257/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1421299493/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2528299467/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4921397929/10000000000) := imul_px (-2528299467/5000000000) (-4921397929/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1222419873/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5025053733/10000000000) := imul_nn (1222419873/2500000000) (5025053733/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2471700533/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5078602071/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1222419873/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5025053733/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (54381308289025311/2300000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2229874235944951981281/94208000000000000000) := imul_nn (54381308289025311/2300000000000000) (2229874235944951981281/94208000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2513499/524288) (2527141/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (9845/2048) (6821/524288) (by norm_num) hx3
  have hc3r : (5102411/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (53774973/500000000) := cos_encl2 _ (9845/2048) (isub (5102411/62500000) (53774973/500000000) (imul_nn (47295129/500000000) (11824783/125000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-6475841/500000000) (6475841/500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2491865637/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4971002761/5000000000) := sin_encl2 _ (9845/2048) (iadd (-2491865637/2500000000) (-4971002761/5000000000) (imul_py (-995515529/1000000000) (-497715639/500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6153629/5000000000) (6153629/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (5102411/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (53774973/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2491865637/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4971002761/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (18532741/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (155235021/2500000000) := imul_nn (18532741/400000000) (155235021/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-1150943773/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-5642326899/10000000000) := imul_px (-1150943773/2000000000) (-5642326899/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (5406719591/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1139908431/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-865039373/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-308636583/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (68621570875388421/2300000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (140689400217985423041/4710400000000000000) := imul_nn (68621570875388421/2300000000000000) (140689400217985423041/4710400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (4930835/1048576) (4965101/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (151/32) (17133/1048576) (by norm_num) hx4
  have hc4r : (-2494711/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (226999483/10000000000) := cos_encl2 _ (151/32) (isub (-2494711/250000000) (226999483/10000000000) (imul_nn (2544051/400000000) (7951221/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-32677943/2000000000) (32677943/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2500209257/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999742351/1000000000) := sin_encl2 _ (151/32) (iadd (-2500209257/2500000000) (-999742351/1000000000) (imul_py (-1249974711/1250000000) (-199969257/200000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-51967/500000000) (51967/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2494711/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (226999483/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2500209257/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-999742351/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-6236779/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (113499769/10000000000) := imul_px (-6236779/1250000000) (113499769/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-5000419707/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2445799111/5000000000) := imul_px (-5000419707/10000000000) (-2445799111/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (5356825359/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1453260481/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-146636477/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1377217847/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (159334353330883533/4600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (326670671018963546781/9420800000000000000) := imul_nn (159334353330883533/4600000000000000) (326670671018963546781/9420800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3378401/1048576) (3417887/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6637/2048) (19743/1048576) (by norm_num) hx5
  have hc5r : (-2492385117/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9930508563/10000000000) := cos_encl2 _ (6637/2048) (isub (-2492385117/2500000000) (-9930508563/10000000000) (imul_py (-2487726609/2500000000) (-1989828519/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1164627/625000000) (1164627/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-73564803/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-401071143/5000000000) := sin_encl2 _ (6637/2048) (iadd (-73564803/625000000) (-401071143/5000000000) (imul_py (-6185483/62500000) (-494750927/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-11709973/625000000) (11709973/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2492385117/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9930508563/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-73564803/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-401071143/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-557314471/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4330768241/10000000000) := imul_px (-557314471/1250000000) (-4330768241/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-105277417/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-43727523/1250000000) := imul_px (-105277417/2000000000) (-43727523/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (898309591/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1482273683/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1278369233/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1464672893/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (177384187453484979/4600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (727353647624781003291/18841600000000000000) := imul_nn (177384187453484979/4600000000000000) (727353647624781003291/18841600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (113071/131072) (118609/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (905/1024) (2769/131072) (by norm_num) hx6
  have hc6r : (386094573/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6505595551/10000000000) := cos_encl2 _ (905/1024) (isub (386094573/625000000) (6505595551/10000000000) (imul_nn (3170423361/5000000000) (6342261997/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-81666777/5000000000) (81666777/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1519152973/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (983182597/1250000000) := sin_encl2 _ (905/1024) (iadd (1519152973/2000000000) (983182597/1250000000) (imul_nn (3864875091/5000000000) (7731475459/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-133985317/10000000000) (133985317/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (386094573/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6505595551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1519152973/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (983182597/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2452332163/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (531179827/2000000000) := imul_nn (2452332163/10000000000) (531179827/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (603069163/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3211061971/10000000000) := imul_nn (603069163/2000000000) (3211061971/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1675320877/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2069086409/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-67530007/200000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2647629601/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (192645104756383521/4600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (987412700458052331669/23552000000000000000) := imul_nn (192645104756383521/4600000000000000) (987412700458052331669/23552000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2191657/524288) (2215639/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (269/64) (11991/524288) (by norm_num) hx7
  have hc7r : (-20300141/40000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1168596199/2500000000) := cos_encl2 _ (269/64) (isub (-20300141/40000000) (-1168596199/2500000000) (imul_py (-4875347577/10000000000) (-4874072469/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-199687673/10000000000) (199687673/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-8842539953/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8617248101/10000000000) := sin_encl2 _ (269/64) (iadd (-8842539953/10000000000) (-8617248101/10000000000) (imul_py (-8731035793/10000000000) (-8728752261/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-696901/62500000) (696901/62500000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-20300141/40000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1168596199/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-8842539953/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-8617248101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1918183749/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-214230173/1250000000) := imul_px (-1918183749/10000000000) (-214230173/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (-3342167217/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1579736913/5000000000) := imul_px (-3342167217/10000000000) (-1579736913/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (286491601/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1212165717/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6718667567/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5807103427/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (205864712626211199/4600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (4220682006538663525713/94208000000000000000) := imul_nn (205864712626211199/4600000000000000) (4220682006538663525713/94208000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (808343/1048576) (859753/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1629/2048) (25705/1048576) (by norm_num) hx8
  have hc8r : (6822747491/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7174987453/10000000000) := cos_encl2 _ (1629/2048) (isub (6822747491/10000000000) (7174987453/10000000000) (imul_nn (1749453957/2500000000) (1749979779/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-175068337/10000000000) (175068337/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3483882237/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7313105117/10000000000) := sin_encl2 _ (1629/2048) (iadd (3483882237/5000000000) (7313105117/10000000000) (imul_nn (178484047/250000000) (7141507711/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-85798703/5000000000) (85798703/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (6822747491/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7174987453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3483882237/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7313105117/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (233508851/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (317092771/1250000000) := imul_nn (233508851/1000000000) (317092771/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (1863063/7812500) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (646393539/2500000000) := imul_nn (1863063/7812500) (646393539/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (753509303/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2480536801/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4333946927/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-3221529271/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (54381308289048279/1150000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (4459748471888103601809/94208000000000000000) := imul_nn (54381308289048279/1150000000000000) (4459748471888103601809/94208000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1733187/524288) (1760189/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (6823/2048) (13501/524288) (by norm_num) hx9
  have hc9r : (-9868756879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-610516219/625000000) := cos_encl2 _ (6823/2048) (isub (-9868756879/10000000000) (-610516219/625000000) (imul_py (-4910068087/5000000000) (-9816880209/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-9724141/2000000000) (9724141/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2140980487/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-65383823/400000000) := sin_encl2 _ (6823/2048) (iadd (-2140980487/10000000000) (-65383823/400000000) (imul_py (-1888101041/10000000000) (-1887475021/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-126439723/5000000000) (126439723/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9868756879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-610516219/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2140980487/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-65383823/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-657917439/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-314619553/1000000000) := imul_px (-657917439/2000000000) (-314619553/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-713660503/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-526476317/10000000000) := imul_px (-713660503/10000000000) (-526476317/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (11948983/250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (226859759/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-504760743/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-937001397/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (22795592420631789/460000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (101600015486273751357/2048000000000000000) := imul_nn (22795592420631789/460000000000000) (101600015486273751357/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (5843819/1048576) (5900437/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (11469/2048) (28309/1048576) (by norm_num) hx10
  have hc10r : (1516608477/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7926681401/10000000000) := cos_encl2 _ (11469/2048) (isub (1516608477/2000000000) (7926681401/10000000000) (imul_nn (3876724283/5000000000) (387813761/500000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-170406181/10000000000) (170406181/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1304261903/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6100208129/10000000000) := sin_encl2 _ (11469/2048) (iadd (-1304261903/2000000000) (-6100208129/10000000000) (imul_py (-6311908961/10000000000) (-6309608683/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-104700277/5000000000) (104700277/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1516608477/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7926681401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1304261903/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-6100208129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (578306771/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (626659479/2500000000) := imul_nn (578306771/2500000000) (626659479/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-1031110049/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-930442291/5000000000) := imul_px (-1031110049/5000000000) (-930442291/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (697796601/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1080378997/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-888728441/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-560889017/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (118695816003472983/2300000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (4867053595210847297097/94208000000000000000) := imul_nn (118695816003472983/2300000000000000) (4867053595210847297097/94208000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (175755/131072) (183157/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (701/512) (3701/131072) (by norm_num) hx11
  have hc11r : (862738473/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (71236241/312500000) := cos_encl2 _ (701/512) (isub (862738473/5000000000) (71236241/312500000) (imul_nn (20021191/100000000) (1001458779/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-138321077/5000000000) (138321077/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4868451063/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1970783627/2000000000) := sin_encl2 _ (701/512) (iadd (4868451063/5000000000) (1970783627/2000000000) (imul_nn (4896728643/5000000000) (391894519/400000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-1413879/250000000) (1413879/250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (862738473/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (71236241/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4868451063/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1970783627/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (125279743/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (42957087/625000000) := imul_nn (125279743/2500000000) (42957087/625000000) hp11 hc11 (by norm_num)
  have hi11 : (565564947/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (742767327/2500000000) := imul_nn (565564947/2000000000) (742767327/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (102884543/312500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (250441469/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4282002793/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1318910431/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (246005758328919237/4600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (5043662240302862111067/94208000000000000000) := imul_nn (246005758328919237/4600000000000000) (5043662240302862111067/94208000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3370149/1048576) (3431259/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3321/1024) (30555/1048576) (by norm_num) hx12
  have hc12r : (-9978007133/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982938069/2000000000) := cos_encl2 _ (3321/1024) (isub (-9978007133/10000000000) (-1982938069/2000000000) (imul_py (-4974230289/5000000000) (-99442369/100000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-5909311/2000000000) (5909311/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-651930933/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-72364467/1000000000) := sin_encl2 _ (3321/1024) (iadd (-651930933/5000000000) (-72364467/1000000000) (imul_py (-7921629/78125000) (-126692253/1250000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-144946677/5000000000) (144946677/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9978007133/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1982938069/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-651930933/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-72364467/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-576080857/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-688281447/2500000000) := imul_px (-576080857/2000000000) (-688281447/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-376392727/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-40188543/2000000000) := imul_px (-376392727/10000000000) (-40188543/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (411901091/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (281962949/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-7278743/15625000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-2838763577/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (253929986388599301/4600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (520612644487928595717/9420800000000000000) := imul_nn (253929986388599301/4600000000000000) (520612644487928595717/9420800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5176487/1048576) (5239641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2543/512) (31577/1048576) (by norm_num) hx13
  have hc13r : (2224134161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808172793/10000000000) := cos_encl2 _ (2543/512) (isub (2224134161/10000000000) (2808172793/10000000000) (imul_nn (503116579/2000000000) (2516724059/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-145724367/5000000000) (145724367/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4876956943/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1199743423/1250000000) := sin_encl2 _ (2543/512) (iadd (-4876956943/5000000000) (-1199743423/1250000000) (imul_py (-483906241/500000000) (-193474729/200000000) pt33.2 hd13.1 (by norm_num)) (imul_px (-37894533/5000000000) (37894533/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (2224134161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (2808172793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4876956943/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1199743423/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (118526013/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (389423709/5000000000) := imul_nn (118526013/2000000000) (389423709/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-108210017/400000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1278707077/5000000000) := imul_px (-108210017/400000000) (-1278707077/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (251132789/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (303455101/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1472729189/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-5396177731/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3265833445397721/57500000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (669568100501395802661/11776000000000000000) := imul_nn (3265833445397721/57500000000000) (669568100501395802661/11776000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (260497/1048576) (325231/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (143/512) (32367/1048576) (by norm_num) hx14
  have hc14r : (4761410009/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9697590819/10000000000) := cos_encl2 _ (143/512) (isub (4761410009/5000000000) (9697590819/10000000000) (imul_nn (1200989463/1250000000) (9612495133/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-42547843/5000000000) (42547843/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (2458770603/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (3053512813/10000000000) := sin_encl2 _ (143/512) (iadd (2458770603/10000000000) (3053512813/10000000000) (imul_nn (2755485033/10000000000) (2756798383/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-29671443/1000000000) (29671443/1000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4761410009/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (9697590819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (2458770603/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (3053512813/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (2442266799/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (2591791563/10000000000) := imul_nn (2442266799/10000000000) (2591791563/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (630587767/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (816086067/10000000000) := imul_nn (630587767/10000000000) (816086067/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (689359591/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (5626342573/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3366529089/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-286255729/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (268096969909025829/4600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (21471019320831215421/368000000000000000) := imul_nn (268096969909025829/4600000000000000) (21471019320831215421/368000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (1816963/1048576) (1883773/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (1807/1024) (33405/1048576) (by norm_num) hx15
  have hc15r : (-559752639/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-20160217/125000000) := cos_encl2 _ (1807/1024) (isub (-559752639/2500000000) (-20160217/125000000) (imul_py (-385280547/2000000000) (-1925425181/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-312607821/10000000000) (312607821/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1218293081/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (4937032407/5000000000) := sin_encl2 _ (1807/1024) (iadd (1218293081/1250000000) (4937032407/5000000000) (imul_nn (1961543001/2000000000) (9812694457/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-61370357/10000000000) (61370357/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-559752639/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-20160217/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1218293081/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (4937032407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-18065949/312500000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-399174607/10000000000) := imul_px (-18065949/312500000) (-399174607/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (482446853/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (1274737009/5000000000) := imul_nn (482446853/2000000000) (1274737009/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2868687587/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2613583983/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-4320823913/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-1015308823/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (137243141750822679/2300000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1406894002179405662511/23552000000000000000) := imul_nn (137243141750822679/2300000000000000) (1406894002179405662511/23552000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (3273923/1048576) (3342141/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (6461/2048) (34109/1048576) (by norm_num) hx16
  have hc16r : (-10003421051/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989548373/10000000000) := cos_encl2 _ (6461/2048) (isub (-10003421051/10000000000) (-9989548373/10000000000) (imul_py (-4999564901/5000000000) (-4996919811/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-4291249/10000000000) (4291249/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-457181667/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (193409063/10000000000) := sin_encl2 _ (6461/2048) (iadd (-457181667/10000000000) (193409063/10000000000) (imul_py (-329803/25000000) (-32962851/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-325260467/10000000000) (325260467/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-10003421051/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9989548373/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-457181667/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (193409063/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-312607057/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2391504721/10000000000) := imul_px (-312607057/1250000000) (-2391504721/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-7143467/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (48352289/10000000000) := imul_px (-7143467/625000000) (48352289/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (367831131/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (567132649/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-887023877/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-1982265357/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (70122030265368081/1150000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (5750626955486255281809/94208000000000000000) := imul_nn (70122030265368081/1150000000000000) (5750626955486255281809/94208000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 9 (4641801/1048576) (4711415/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4567/1024) (34807/1048576) (by norm_num) hx17
  have hc17r : (-2818983577/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67961131/312500000) := cos_encl2 _ (4567/1024) (isub (-2818983577/10000000000) (-67961131/312500000) (imul_py (-1248778943/5000000000) (-2496181883/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-321425691/10000000000) (321425691/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (-9765993879/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2398712127/2500000000) := sin_encl2 _ (4567/1024) (iadd (-9765993879/10000000000) (-2398712127/2500000000) (imul_py (-9683088589/10000000000) (-4838876899/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-8290529/1000000000) (8290529/1000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2818983577/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-67961131/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (-9765993879/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2398712127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-683704353/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-100922969/2000000000) := imul_px (-683704353/10000000000) (-100922969/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (-473720569/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-445263981/2000000000) := imul_px (-473720569/2000000000) (-445263981/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (-157936611/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (5827621/25000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (-680372223/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (-2104292631/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (35768350503953397/575000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (293332123703353136307/4710400000000000000) := imul_nn (35768350503953397/575000000000000) (293332123703353136307/4710400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 9 (2965977/524288) (3001383/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (11655/2048) (17703/524288) (by norm_num) hx18
  have hc18r : (4051772889/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (8485266239/10000000000) := cos_encl2 _ (11655/2048) (isub (4051772889/5000000000) (8485266239/10000000000) (imul_nn (8292041161/10000000000) (1037096357/1250000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-188495383/10000000000) (188495383/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (-5862583197/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5299106753/10000000000) := sin_encl2 _ (11655/2048) (iadd (-5862583197/10000000000) (-5299106753/10000000000) (imul_py (-111648723/200000000) (-27896269/50000000) pt48.2 hd18.1 (by norm_num)) (imul_px (-280147047/10000000000) (280147047/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (4051772889/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (8485266239/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (-5862583197/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-5299106753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (1825681159/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (1999997579/10000000000) := imul_nn (1825681159/10000000000) (1999997579/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-1381824903/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-298464389/2500000000) := imul_px (-1381824903/10000000000) (-298464389/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (1509807937/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (4331045979/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (-8185547133/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (-2701221409/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-216552299/1000000000) (-731313219/10000000000) hM hS18 (by norm_num)
  have e2 := imul_px (-88179138403/5000000000) (-29067491249/2500000000) hT hI18 (by norm_num)
  have e3 := icmul (16431130431/5000000000) (17999978211/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (-72830769467/5000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (-81001321793/10000000000) := iadd (-72830769467/5000000000) (-81001321793/10000000000) (iadd (-44630949949/2500000000) (-23400255643/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (32493692557/10000000000) (46656368427/5000000000) hT hS18 (by norm_num)
  have f2 := imul_nx (2616808239/10000000000) (4092773567/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (-12436424127/5000000000) (-2686179501/1250000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (24945177499/5000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (115568776869/10000000000) := isub (24945177499/5000000000) (115568776869/10000000000) (isub (2840091899/1000000000) (18139185723/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-99999879/1000000000) (-884314311/10000000000) hM hr18 (by norm_num)
  have u2 := imul_px (-14885764799/5000000000) (-25693890879/10000000000) hT hi18 (by norm_num)
  have hY := iadd (-7692882097/2500000000) (-2657820519/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (39291833639/10000000000) (21545055017/5000000000) hT hr18 (by norm_num)
  have v2 := imul_nx (578274753/10000000000) (172728113/2500000000) hM hi18 (by norm_num)
  have hYI := isub (38600921187/10000000000) (42511835281/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-31/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4644483319827/10000000000) (-579284303373/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (6732837843/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-58055971221/625000000) (-423035375349/5000000000) hw hr18 (by norm_num)
  have g2 := imul_px (-9303603/100000000) (0) hwi hi18 (by norm_num)
  have hZ := iadd (-232456474959/2500000000) (-423035375349/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (1346565939/10000000000) hwi hr18 (by norm_num)
  have g4 := imul_nx (553266354123/10000000000) (641786271291/10000000000) hw hi18 (by norm_num)
  have hZI := isub (-641786271291/10000000000) (-68989973523/1250000000) g3 g4 (by norm_num)
  have hPR2 : (-34169296469/2500000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (-13906510363/2000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (25663204619/10000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (11714141509/1250000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13906510363/2000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_neg (d := (13906510363/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (25663204619/10000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (1/2) (33/64) (2029719/94208) (1977215/8388608) (13906510363/2000000000) (25663204619/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (495/23) ≤ t) (h4 : t ≤ (2029719/94208)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (495/23) ≤ t ∧ t ≤ (2029719/94208) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp51 rp52 h1 h2
  have hx2r : (34310785437671193/2300000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (703447001090377712823/47104000000000000000) := imul_nn (34310785437671193/2300000000000000) (703447001090377712823/47104000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2465417/1048576) (2482551/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (151/64) (8567/1048576) (by norm_num) hx2
  have hc2r : (-1430221821/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3517848683/5000000000) := cos_encl2 _ (151/64) (isub (-1430221821/2000000000) (-3517848683/5000000000) (imul_py (-7093521611/10000000000) (-354664243/500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-28793747/5000000000) (28793747/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (6990352257/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1421299493/2000000000) := sin_encl2 _ (151/64) (iadd (6990352257/10000000000) (1421299493/2000000000) (imul_nn (1762076809/2500000000) (3524271243/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-57954979/10000000000) (57954979/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1430221821/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3517848683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (6990352257/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1421299493/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1000425877/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-608548063/1250000000) := imul_px (-1000425877/2000000000) (-608548063/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (2418503869/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4970923989/10000000000) := imul_nn (2418503869/5000000000) (4970923989/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (999574123/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (641451937/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2418503869/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4970923989/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp53 rp54 h1 h2
  have hx3r : (54381308289025311/2300000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2229874235944951981281/94208000000000000000) := imul_nn (54381308289025311/2300000000000000) (2229874235944951981281/94208000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2513499/524288) (2527141/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (9845/2048) (6821/524288) (by norm_num) hx3
  have hc3r : (5102411/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (53774973/500000000) := cos_encl2 _ (9845/2048) (isub (5102411/62500000) (53774973/500000000) (imul_nn (47295129/500000000) (11824783/125000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-6475841/500000000) (6475841/500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2491865637/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4971002761/5000000000) := sin_encl2 _ (9845/2048) (iadd (-2491865637/2500000000) (-4971002761/5000000000) (imul_py (-995515529/1000000000) (-497715639/500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6153629/5000000000) (6153629/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (5102411/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (53774973/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2491865637/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4971002761/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (227716579/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (305186047/5000000000) := imul_nn (227716579/5000000000) (305186047/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1131355469/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-554629833/1000000000) := imul_px (-1131355469/2000000000) (-554629833/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (5453303773/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (574198759/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-819769607/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-575374341/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4r : (68621570875388421/2300000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (140689400217985423041/4710400000000000000) := imul_nn (68621570875388421/2300000000000000) (140689400217985423041/4710400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (4930835/1048576) (4965101/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (151/32) (17133/1048576) (by norm_num) hx4
  have hc4r : (-2494711/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (226999483/10000000000) := cos_encl2 _ (151/32) (isub (-2494711/250000000) (226999483/10000000000) (imul_nn (2544051/400000000) (7951221/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-32677943/2000000000) (32677943/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2500209257/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999742351/1000000000) := sin_encl2 _ (151/32) (iadd (-2500209257/2500000000) (-999742351/1000000000) (imul_py (-1249974711/1250000000) (-199969257/200000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-51967/500000000) (51967/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2494711/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (226999483/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2500209257/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-999742351/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-24412553/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (111067711/10000000000) := imul_px (-24412553/5000000000) (111067711/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-489327139/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4786781261/10000000000) := imul_px (-489327139/1000000000) (-4786781261/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (5404478667/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5853055301/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5713040997/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2681077801/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5r : (159334353330883533/4600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (326670671018963546781/9420800000000000000) := imul_nn (159334353330883533/4600000000000000) (326670671018963546781/9420800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3378401/1048576) (3417887/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6637/2048) (19743/1048576) (by norm_num) hx5
  have hc5r : (-2492385117/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9930508563/10000000000) := cos_encl2 _ (6637/2048) (isub (-2492385117/2500000000) (-9930508563/10000000000) (imul_py (-2487726609/2500000000) (-1989828519/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1164627/625000000) (1164627/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-73564803/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-401071143/5000000000) := sin_encl2 _ (6637/2048) (iadd (-73564803/625000000) (-401071143/5000000000) (imul_py (-6185483/62500000) (-494750927/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-11709973/625000000) (11709973/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2492385117/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9930508563/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-73564803/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-401071143/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-869558663/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4223218021/10000000000) := imul_px (-869558663/2000000000) (-4223218021/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-513314827/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-85283189/2500000000) := imul_px (-513314827/10000000000) (-85283189/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (132085669/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (10186483/62500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-389147239/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-2851644179/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp59 rp60 h1 h2
  have hx6r : (177384187453484979/4600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (727353647624781003291/18841600000000000000) := imul_nn (177384187453484979/4600000000000000) (727353647624781003291/18841600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (113071/131072) (118609/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (905/1024) (2769/131072) (by norm_num) hx6
  have hc6r : (386094573/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6505595551/10000000000) := cos_encl2 _ (905/1024) (isub (386094573/625000000) (6505595551/10000000000) (imul_nn (3170423361/5000000000) (6342261997/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-81666777/5000000000) (81666777/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1519152973/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (983182597/1250000000) := sin_encl2 _ (905/1024) (iadd (1519152973/2000000000) (983182597/1250000000) (imul_nn (3864875091/5000000000) (7731475459/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-133985317/10000000000) (133985317/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (386094573/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6505595551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1519152973/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (983182597/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2384628197/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2582575343/10000000000) := imul_nn (2384628197/10000000000) (2582575343/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1466049087/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (31224113/100000000) := imul_nn (1466049087/5000000000) (31224113/100000000) hp6 hs6 (by norm_num)
  have hS6 : (3441313549/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4212412623/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-65885153/200000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1290438529/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp61 rp62 h1 h2
  have hx7r : (192645104756383521/4600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (987412700458052331669/23552000000000000000) := imul_nn (192645104756383521/4600000000000000) (987412700458052331669/23552000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2191657/524288) (2215639/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (269/64) (11991/524288) (by norm_num) hx7
  have hc7r : (-20300141/40000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1168596199/2500000000) := cos_encl2 _ (269/64) (isub (-20300141/40000000) (-1168596199/2500000000) (imul_py (-4875347577/10000000000) (-4874072469/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-199687673/10000000000) (199687673/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-8842539953/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8617248101/10000000000) := sin_encl2 _ (269/64) (iadd (-8842539953/10000000000) (-8617248101/10000000000) (imul_py (-8731035793/10000000000) (-8728752261/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-696901/62500000) (696901/62500000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-20300141/40000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1168596199/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-8842539953/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-8617248101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-930369759/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-831258157/5000000000) := imul_px (-930369759/5000000000) (-831258157/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3242078669/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1532427921/5000000000) := imul_px (-3242078669/10000000000) (-1532427921/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1580574031/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2549896309/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6536336319/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-56457329/100000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp63 rp64 h1 h2
  have hx8r : (205864712626211199/4600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (4220682006538663525713/94208000000000000000) := imul_nn (205864712626211199/4600000000000000) (4220682006538663525713/94208000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (808343/1048576) (859753/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1629/2048) (25705/1048576) (by norm_num) hx8
  have hc8r : (6822747491/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7174987453/10000000000) := cos_encl2 _ (1629/2048) (isub (6822747491/10000000000) (7174987453/10000000000) (imul_nn (1749453957/2500000000) (1749979779/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-175068337/10000000000) (175068337/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3483882237/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7313105117/10000000000) := sin_encl2 _ (1629/2048) (iadd (3483882237/5000000000) (7313105117/10000000000) (imul_nn (178484047/250000000) (7141507711/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-85798703/5000000000) (85798703/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (6822747491/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7174987453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3483882237/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7313105117/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (565109447/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2455644941/10000000000) := imul_nn (565109447/2500000000) (2455644941/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2308483223/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2502915817/10000000000) := imul_nn (2308483223/10000000000) (2502915817/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3841011819/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4004433/8000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-528481637/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-3142817083/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp65 rp66 h1 h2
  have hx9r : (54381308289048279/1150000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (4459748471888103601809/94208000000000000000) := imul_nn (54381308289048279/1150000000000000) (4459748471888103601809/94208000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1733187/524288) (1760189/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (6823/2048) (13501/524288) (by norm_num) hx9
  have hc9r : (-9868756879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-610516219/625000000) := cos_encl2 _ (6823/2048) (isub (-9868756879/10000000000) (-610516219/625000000) (imul_py (-4910068087/5000000000) (-9816880209/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-9724141/2000000000) (9724141/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2140980487/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-65383823/400000000) := sin_encl2 _ (6823/2048) (iadd (-2140980487/10000000000) (-65383823/400000000) (imul_py (-1888101041/10000000000) (-1887475021/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-126439723/5000000000) (126439723/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9868756879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-610516219/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2140980487/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-65383823/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1589283511/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-760003541/2500000000) := imul_px (-1589283511/5000000000) (-760003541/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-689575197/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-508708199/10000000000) := imul_px (-689575197/10000000000) (-508708199/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (662444797/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (982763543/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-4917428293/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1825762641/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp67 rp68 h1 h2
  have hx10r : (22795592420631789/460000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (101600015486273751357/2048000000000000000) := imul_nn (22795592420631789/460000000000000) (101600015486273751357/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (5843819/1048576) (5900437/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (11469/2048) (28309/1048576) (by norm_num) hx10
  have hc10r : (1516608477/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7926681401/10000000000) := cos_encl2 _ (11469/2048) (isub (1516608477/2000000000) (7926681401/10000000000) (imul_nn (3876724283/5000000000) (387813761/500000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-170406181/10000000000) (170406181/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1304261903/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6100208129/10000000000) := sin_encl2 _ (11469/2048) (iadd (-1304261903/2000000000) (-6100208129/10000000000) (imul_py (-6311908961/10000000000) (-6309608683/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-104700277/5000000000) (104700277/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1516608477/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7926681401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1304261903/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-6100208129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1115740579/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (483611487/2000000000) := imul_nn (1115740579/5000000000) (483611487/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (-397868923/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-224390469/1250000000) := imul_px (-397868923/2000000000) (-224390469/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (578785191/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4383584521/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-1726693227/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2723324517/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp69 rp70 h1 h2
  have hx11r : (118695816003472983/2300000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (4867053595210847297097/94208000000000000000) := imul_nn (118695816003472983/2300000000000000) (4867053595210847297097/94208000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (175755/131072) (183157/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (701/512) (3701/131072) (by norm_num) hx11
  have hc11r : (862738473/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (71236241/312500000) := cos_encl2 _ (701/512) (isub (862738473/5000000000) (71236241/312500000) (imul_nn (20021191/100000000) (1001458779/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-138321077/5000000000) (138321077/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4868451063/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1970783627/2000000000) := sin_encl2 _ (701/512) (iadd (4868451063/5000000000) (1970783627/2000000000) (imul_nn (4896728643/5000000000) (391894519/400000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-1413879/250000000) (1413879/250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (862738473/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (71236241/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4868451063/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1970783627/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (120672711/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (331019141/5000000000) := imul_nn (120672711/2500000000) (331019141/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2723834427/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1430905933/5000000000) := imul_nn (2723834427/10000000000) (1430905933/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (3376616799/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5045622803/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4182938481/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-161552323/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp71 rp72 h1 h2
  have hx12r : (246005758328919237/4600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (5043662240302862111067/94208000000000000000) := imul_nn (246005758328919237/4600000000000000) (5043662240302862111067/94208000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3370149/1048576) (3431259/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3321/1024) (30555/1048576) (by norm_num) hx12
  have hc12r : (-9978007133/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982938069/2000000000) := cos_encl2 _ (3321/1024) (isub (-9978007133/10000000000) (-1982938069/2000000000) (imul_py (-4974230289/5000000000) (-99442369/100000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-5909311/2000000000) (5909311/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-651930933/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-72364467/1000000000) := sin_encl2 _ (3321/1024) (iadd (-651930933/5000000000) (-72364467/1000000000) (imul_py (-7921629/78125000) (-126692253/1250000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-144946677/5000000000) (144946677/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9978007133/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1982938069/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-651930933/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-72364467/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1385355331/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1324139873/5000000000) := imul_px (-1385355331/5000000000) (-1324139873/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-362058669/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-38658061/2000000000) := imul_px (-362058669/10000000000) (-38658061/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (605906137/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2397343057/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-90899943/200000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-2778127473/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13r : (253929986388599301/4600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (520612644487928595717/9420800000000000000) := imul_nn (253929986388599301/4600000000000000) (520612644487928595717/9420800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5176487/1048576) (5239641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2543/512) (31577/1048576) (by norm_num) hx13
  have hc13r : (2224134161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808172793/10000000000) := cos_encl2 _ (2543/512) (isub (2224134161/10000000000) (2808172793/10000000000) (imul_nn (503116579/2000000000) (2516724059/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-145724367/5000000000) (145724367/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4876956943/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1199743423/1250000000) := sin_encl2 _ (2543/512) (iadd (-4876956943/5000000000) (-1199743423/1250000000) (imul_py (-483906241/500000000) (-193474729/200000000) pt33.2 hd13.1 (by norm_num)) (imul_px (-37894533/5000000000) (37894533/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (2224134161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (2808172793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4876956943/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1199743423/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (569348743/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (149650099/2000000000) := imul_nn (569348743/10000000000) (149650099/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2598975003/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1228473393/5000000000) := imul_px (-2598975003/10000000000) (-1228473393/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (7345343/62500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (196599597/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-7143972153/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-5235074259/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp75 rp76 h1 h2
  have hx14r : (3265833445397721/57500000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (669568100501395802661/11776000000000000000) := imul_nn (3265833445397721/57500000000000) (669568100501395802661/11776000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (260497/1048576) (325231/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (143/512) (32367/1048576) (by norm_num) hx14
  have hc14r : (4761410009/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9697590819/10000000000) := cos_encl2 _ (143/512) (isub (4761410009/5000000000) (9697590819/10000000000) (imul_nn (1200989463/1250000000) (9612495133/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-42547843/5000000000) (42547843/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (2458770603/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (3053512813/10000000000) := sin_encl2 _ (143/512) (iadd (2458770603/10000000000) (3053512813/10000000000) (imul_nn (2755485033/10000000000) (2756798383/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-29671443/1000000000) (29671443/1000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4761410009/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (9697590819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (2458770603/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (3053512813/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1171803477/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (2428801/9765625) := imul_nn (1171803477/5000000000) (2428801/9765625) hp14 hc14 (by norm_num)
  have hi14 : (302557009/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (195779759/2500000000) := imul_nn (302557009/5000000000) (195779759/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (1759430917/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (352042861/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1307771627/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-4451955223/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp77 rp78 h1 h2
  have hx15r : (268096969909025829/4600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (21471019320831215421/368000000000000000) := imul_nn (268096969909025829/4600000000000000) (21471019320831215421/368000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (1816963/1048576) (1883773/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (1807/1024) (33405/1048576) (by norm_num) hx15
  have hc15r : (-559752639/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-20160217/125000000) := cos_encl2 _ (1807/1024) (isub (-559752639/2500000000) (-20160217/125000000) (imul_py (-385280547/2000000000) (-1925425181/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-312607821/10000000000) (312607821/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1218293081/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (4937032407/5000000000) := sin_encl2 _ (1807/1024) (iadd (1218293081/1250000000) (4937032407/5000000000) (imul_nn (1961543001/2000000000) (9812694457/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-61370357/10000000000) (61370357/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-559752639/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-20160217/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1218293081/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (4937032407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-554158989/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-76527309/2000000000) := imul_px (-554158989/10000000000) (-76527309/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (2312293837/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2443848133/10000000000) := imul_nn (2312293837/10000000000) (2443848133/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (592940569/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (5250049231/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-2113282149/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-200810709/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp79 rp80 h1 h2
  have hx16r : (137243141750822679/2300000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1406894002179405662511/23552000000000000000) := imul_nn (137243141750822679/2300000000000000) (1406894002179405662511/23552000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (3273923/1048576) (3342141/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (6461/2048) (34109/1048576) (by norm_num) hx16
  have hc16r : (-10003421051/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989548373/10000000000) := cos_encl2 _ (6461/2048) (isub (-10003421051/10000000000) (-9989548373/10000000000) (imul_py (-4999564901/5000000000) (-4996919811/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-4291249/10000000000) (4291249/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-457181667/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (193409063/10000000000) := sin_encl2 _ (6461/2048) (iadd (-457181667/10000000000) (193409063/10000000000) (imul_py (-329803/25000000) (-32962851/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-325260467/10000000000) (325260467/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-10003421051/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9989548373/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-457181667/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (193409063/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-74838401/312500000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1145056219/5000000000) := imul_px (-74838401/312500000) (-1145056219/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-109449741/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (578779/125000000) := imul_px (-109449741/10000000000) (578779/125000000) hp16 hs16 (by norm_num)
  have hS16 : (569874013/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (2959936793/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-4336014039/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-196180477/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp81 rp82 h1 h2
  have hx17r : (70122030265368081/1150000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (5750626955486255281809/94208000000000000000) := imul_nn (70122030265368081/1150000000000000) (5750626955486255281809/94208000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 9 (4641801/1048576) (4711415/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4567/1024) (34807/1048576) (by norm_num) hx17
  have hc17r : (-2818983577/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67961131/312500000) := cos_encl2 _ (4567/1024) (isub (-2818983577/10000000000) (-67961131/312500000) (imul_py (-1248778943/5000000000) (-2496181883/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-321425691/10000000000) (321425691/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (-9765993879/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2398712127/2500000000) := sin_encl2 _ (4567/1024) (iadd (-9765993879/10000000000) (-2398712127/2500000000) (imul_py (-9683088589/10000000000) (-4838876899/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-8290529/1000000000) (8290529/1000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2818983577/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-67961131/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (-9765993879/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2398712127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-654097593/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-30172709/625000000) := imul_px (-654097593/10000000000) (-30172709/625000000) hp17 hc17 (by norm_num)
  have hi17 : (-1133017081/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-2129912849/10000000000) := imul_px (-1133017081/5000000000) (-2129912849/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-4211179/500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2477173449/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (-6602048201/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (-4091717619/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (-119988089/1000000000) (40795797/10000000000) hM hS17 (by norm_num)
  have e2 := imul_px (-71120831949/5000000000) (-88060879191/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-11119659081/10000000000) (-512936053/625000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (-154561203869/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (-48113530121/5000000000) := iadd (-154561203869/10000000000) (-48113530121/5000000000) (iadd (-35860386197/2500000000) (-44010041697/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-907301931/5000000000) (53370902851/10000000000) hT hS17 (by norm_num)
  have f2 := imul_nx (1917992633/10000000000) (1598933549/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (-19261290377/5000000000) (-36208518433/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (31196047473/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (22493872743/2500000000) := isub (31196047473/10000000000) (22493872743/2500000000) (isub (-62655887/125000000) (25726455109/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (226295317/10000000000) (158414261/5000000000) hM hr17 (by norm_num)
  have u2 := imul_px (-4882188979/1000000000) (-22919714353/5000000000) hT hi17 (by norm_num)
  have hY := iadd (-48595594473/10000000000) (-5690325023/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-14092585687/10000000000) (-10389906751/10000000000) hT hr17 (by norm_num)
  have v2 := imul_nx (998396647/10000000000) (548805149/5000000000) hM hi17 (by norm_num)
  have hYI := isub (-3038039197/2000000000) (-5694151699/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-928895687403/2000000000) (-4634269544171/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3362771739/5000000000) (6732837843/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (111862773107/5000000000) (949356927/31250000) hw hr17 (by norm_num)
  have g2 := imul_px (-190710507/625000000) (-1432482147/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (110337089051/5000000000) (302361734493/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-440393303/5000000000) (-64936917/2000000000) hwi hr17 (by norm_num)
  have g4 := imul_nx (197411804957/2000000000) (210490936059/2000000000) hw hi17 (by norm_num)
  have hZI := isub (-1053335466901/10000000000) (-98738370937/1000000000) g3 g4 (by norm_num)
  have hPR2 : (-13071816761/1000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (-70447097639/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1586339501/500000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (92730472743/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (70447097639/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_neg (d := (70447097639/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (1586339501/500000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (33/64) (17/32) (2029719/94208) (1946435/8388608) (70447097639/10000000000) (1586339501/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (2029719/94208) ≤ t) (h4 : t ≤ (1015959/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2029719/94208) ≤ t ∧ t ≤ (1015959/47104) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (703447001088530668533/47104000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (352104558207702174903/23552000000000000000) := imul_nn (703447001088530668533/47104000000000000000) (352104558207702174903/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (620561/262144) (624879/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (4865/2048) (2159/262144) (by norm_num) hx2
  have hc2r : (-7263273441/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3574412069/5000000000) := cos_encl2 _ (4865/2048) (isub (-7263273441/10000000000) (-3574412069/5000000000) (imul_py (-720617099/1000000000) (-7205926589/10000000000) pt83.1 hd2.1 (by norm_num)) (imul_px (-57102451/10000000000) (57102451/10000000000) pt83.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (859218479/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6992682039/10000000000) := sin_encl2 _ (4865/2048) (iadd (859218479/1250000000) (6992682039/10000000000) (imul_nn (3466548681/5000000000) (6933332509/10000000000) pt83.2 hd2.1 (by norm_num)) (imul_nx (-5934953/1000000000) (5934953/1000000000) pt83.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7263273441/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3574412069/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (859218479/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6992682039/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1027182223/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2500264471/5000000000) := imul_px (-1027182223/2000000000) (-2500264471/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (601014487/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (988914811/2000000000) := imul_nn (601014487/1250000000) (988914811/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (972817777/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2499735529/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (601014487/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (988914811/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1114937117970627931491/47104000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1116145042183867555041/47104000000000000000) := imul_nn (1114937117970627931491/47104000000000000000) (1116145042183867555041/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5054275/1048576) (5081277/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4949/1024) (13501/1048576) (by norm_num) hx3
  have hc3r : (1075345843/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1331085741/10000000000) := cos_encl2 _ (4949/1024) (isub (1075345843/10000000000) (1331085741/10000000000) (imul_nn (601582961/5000000000) (601632831/5000000000) pt84.1 hd3.1 (by norm_num)) (imul_nx (-127820079/10000000000) (127820079/10000000000) pt84.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9942836357/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4955514023/5000000000) := sin_encl2 _ (4949/1024) (iadd (-9942836357/10000000000) (-4955514023/5000000000) (imul_py (-9927343641/10000000000) (-4963260381/5000000000) pt84.2 hd3.1 (by norm_num)) (imul_px (-3873179/2500000000) (3873179/2500000000) pt84.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1075345843/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1331085741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9942836357/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4955514023/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (610284591/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (96062867/1250000000) := imul_nn (610284591/10000000000) (96062867/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (-5740500923/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2812373219/5000000000) := imul_px (-5740500923/10000000000) (-2812373219/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1368593369/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2883986997/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-932385027/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-680172383/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1406894002178005156401/47104000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (70420911641495326401/2355200000000000000) := imul_nn (1406894002178005156401/47104000000000000000) (70420911641495326401/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (4965091/1048576) (4999453/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9731/2048) (17181/1048576) (by norm_num) hx4
  have hc4r : (4537621/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (277192453/5000000000) := cos_encl2 _ (9731/2048) (isub (4537621/200000000) (277192453/5000000000) (imul_nn (390606757/10000000000) (390659199/10000000000) pt85.1 hd4.1 (by norm_num)) (imul_nx (-163725707/10000000000) (163725707/10000000000) pt85.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4999383669/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9984624043/10000000000) := sin_encl2 _ (9731/2048) (iadd (-4999383669/5000000000) (-9984624043/10000000000) (imul_py (-2498091589/2500000000) (-399641001/400000000) pt85.2 hd4.1 (by norm_num)) (imul_px (-3200491/5000000000) (3200491/5000000000) pt85.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4537621/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (277192453/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4999383669/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9984624043/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (22201939/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (6929813/250000000) := imul_nn (22201939/2000000000) (6929813/250000000) hp4 hc4 (by norm_num)
  have hi4 : (-4999384861/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-610666953/1250000000) := imul_px (-4999384861/10000000000) (-610666953/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (5585383171/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3022583257/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-185367809/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5565508007/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (3266706710185935290073/94208000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (163512293207954000541/4710400000000000000) := imul_nn (3266706710185935290073/94208000000000000000) (163512293207954000541/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3417857/1048576) (3457279/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3357/1024) (19711/1048576) (by norm_num) hx5
  have hc5r : (-9932295153/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4939650531/5000000000) := cos_encl2 _ (3357/1024) (isub (-9932295153/10000000000) (-4939650531/5000000000) (imul_py (-619167079/625000000) (-9904922951/10000000000) pt86.1 hd5.1 (by norm_num)) (imul_nx (-25621889/10000000000) (25621889/10000000000) pt86.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-154924489/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294138817/2500000000) := sin_encl2 _ (3357/1024) (iadd (-154924489/1000000000) (-294138817/2500000000) (imul_py (-1363020489/10000000000) (-1362779669/10000000000) pt86.2 hd5.1 (by norm_num)) (imul_nx (-186224401/10000000000) (186224401/10000000000) pt86.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9932295153/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4939650531/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-154924489/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-294138817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-88837183/200000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4308436271/10000000000) := imul_px (-88837183/200000000) (-4308436271/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-692843647/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-102620891/2000000000) := imul_px (-692843647/10000000000) (-102620891/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (1143524021/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1736730243/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1324922707/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-3039306231/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (3636768238120202808999/94208000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (364070831719673946651/9420800000000000000) := imul_nn (3636768238120202808999/94208000000000000000) (364070831719673946651/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (948189/1048576) (992291/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1895/2048) (22051/1048576) (by norm_num) hx6
  have hc6r : (1169338579/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3091994381/5000000000) := cos_encl2 _ (1895/2048) (isub (1169338579/2000000000) (3091994381/5000000000) (imul_nn (60146757/100000000) (6016005957/10000000000) pt87.1 hd6.1 (by norm_num)) (imul_px (-33596561/2000000000) (33596561/2000000000) pt87.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (31438763/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2028620977/2500000000) := sin_encl2 _ (1895/2048) (iadd (31438763/40000000) (2028620977/2500000000) (imul_nn (7986204181/10000000000) (7987970477/10000000000) pt87.2 hd6.1 (by norm_num)) (imul_px (-126513431/10000000000) (126513431/10000000000) pt87.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1169338579/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3091994381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (31438763/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2028620977/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1160502021/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (252460367/1000000000) := imul_nn (1160502021/5000000000) (252460367/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (1560059193/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (414090659/1250000000) := imul_nn (1560059193/5000000000) (414090659/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (3464528063/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4261333913/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3504495149/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-276588719/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (3949650801828505089501/94208000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (494241232281247989909/11776000000000000000) := imul_nn (3949650801828505089501/94208000000000000000) (494241232281247989909/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2215471/524288) (2239441/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (8701/2048) (11985/524288) (by norm_num) hx7
  have hc7r : (-4678421459/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1067092547/2500000000) := cos_encl2 _ (8701/2048) (isub (-4678421459/10000000000) (-1067092547/2500000000) (imul_py (-894796061/2000000000) (-2236405671/5000000000) pt88.1 hd7.1 (by norm_num)) (imul_nx (-102220577/5000000000) (102220577/5000000000) pt88.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-452281139/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1104842437/1250000000) := sin_encl2 _ (8701/2048) (iadd (-452281139/500000000) (-1104842437/1250000000) (imul_py (-4471674749/5000000000) (-4470506389/5000000000) pt88.2 hd7.1 (by norm_num)) (imul_nx (-51136641/5000000000) (51136641/5000000000) pt88.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4678421459/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1067092547/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-452281139/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1104842437/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-176827777/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-782489011/5000000000) := imul_px (-176827777/1000000000) (-782489011/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3418925339/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-3240682613/10000000000) := imul_px (-3418925339/10000000000) (-3240682613/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1696250293/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2696355891/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-865427561/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-6006569803/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (4220682006534957258819/94208000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2112627349244409722193/47104000000000000000) := imul_nn (4220682006534957258819/94208000000000000000) (2112627349244409722193/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (859239/1048576) (910233/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (27/32) (25497/1048576) (by norm_num) hx8
  have hc8r : (6463018791/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6828330809/10000000000) := cos_encl2 _ (27/32) (isub (6463018791/10000000000) (6828330809/10000000000) (imul_nn (1661173081/2500000000) (1661664319/2500000000) pt89.1 hd8.1 (by norm_num)) (imul_px (-181673533/10000000000) (181673533/10000000000) pt89.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (7307580851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (954128457/1250000000) := sin_encl2 _ (27/32) (iadd (7307580851/10000000000) (954128457/1250000000) (imul_nn (7469199867/10000000000) (2918519/3906250) pt89.2 hd8.1 (by norm_num)) (imul_px (-20202377/1250000000) (20202377/1250000000) pt89.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (6463018791/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (6828330809/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (7307580851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (954128457/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (442394239/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1207090243/5000000000) := imul_nn (442394239/2000000000) (1207090243/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1250511477/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (26986839/100000000) := imul_nn (1250511477/5000000000) (26986839/100000000) hp8 hs8 (by norm_num)
  have hS8 : (244263843/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5110536377/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2211198767/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-3307885903/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1114937117971098826299/23552000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2232290084366833954449/47104000000000000000) := imul_nn (1114937117971098826299/23552000000000000000) (2232290084366833954449/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3520153/1048576) (3574119/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (433/128) (26983/1048576) (by norm_num) hx9
  have hc9r : (-488597289/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-602861561/625000000) := cos_encl2 _ (433/128) (isub (-488597289/500000000) (-602861561/625000000) (imul_py (-2427618229/2500000000) (-121340723/125000000) pt90.1 hd9.1 (by norm_num)) (imul_nx (-1921027/312500000) (1921027/312500000) pt90.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-659688217/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-53455071/250000000) := sin_encl2 _ (433/128) (iadd (-659688217/2500000000) (-53455071/250000000) (imul_py (-95554933/400000000) (-2388082383/10000000000) pt90.2 hd9.1 (by norm_num)) (imul_nx (-249879543/10000000000) (249879543/10000000000) pt90.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-488597289/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-602861561/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-659688217/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-53455071/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1628658407/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-3106748501/10000000000) := imul_px (-1628658407/5000000000) (-3106748501/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-879584709/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-172169981/2500000000) := imul_px (-879584709/10000000000) (-172169981/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (325452337/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (500946969/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5301982243/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3996565827/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (467360071236488223609/9420800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (50855044532479222077/1024000000000000000) := imul_nn (467360071236488223609/9420800000000000000) (50855044532479222077/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2950051/524288) (2978397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (11579/2048) (14173/524288) (by norm_num) hx10
  have hc10r : (61889573/78125000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8243072029/10000000000) := cos_encl2 _ (11579/2048) (isub (61889573/78125000) (8243072029/10000000000) (imul_nn (8080991799/10000000000) (4041972787/5000000000) pt91.1 hd10.1 (by norm_num)) (imul_nx (-31825291/2000000000) (31825291/2000000000) pt91.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1220988443/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5665727181/10000000000) := sin_encl2 _ (11579/2048) (iadd (-1220988443/2000000000) (-5665727181/10000000000) (imul_py (-5886410109/10000000000) (-5884259287/10000000000) pt91.2 hd10.1 (by norm_num)) (imul_px (-109266053/5000000000) (109266053/5000000000) pt91.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (61889573/78125000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8243072029/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1220988443/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-5665727181/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2416585921/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (325836183/1250000000) := imul_nn (2416585921/10000000000) (325836183/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (-120659571/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-1728345023/10000000000) := imul_px (-120659571/625000000) (-1728345023/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (613498119/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (230523867/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7232535379/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-114498217/200000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (2433526797603567470523/47104000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2436163283457866438217/47104000000000000000) := imul_nn (2433526797603567470523/47104000000000000000) (2436163283457866438217/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (732555/524288) (761973/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (2919/2048) (14709/524288) (by norm_num) hx11
  have hc11r : (292936733/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (345498441/2000000000) := cos_encl2 _ (2919/2048) (isub (292936733/2500000000) (345498441/2000000000) (imul_nn (289866853/2000000000) (181238109/1250000000) pt92.1 hd11.1 (by norm_num)) (imul_px (-277587333/10000000000) (277587333/10000000000) pt92.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (615609953/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (198700157/200000000) := sin_encl2 _ (2919/2048) (iadd (615609953/625000000) (198700157/200000000) (imul_nn (9890436607/10000000000) (9894330491/10000000000) pt92.2 hd11.1 (by norm_num)) (imul_px (-40677359/10000000000) (40677359/10000000000) pt92.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (292936733/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (345498441/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (615609953/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (198700157/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (340302789/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (520858709/10000000000) := imul_nn (340302789/10000000000) (520858709/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (286060109/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2995518787/10000000000) := imul_nn (286060109/1000000000) (2995518787/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (425974173/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5131336049/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4371934289/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2729392063/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (5043662240299147725297/94208000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2524563275012873943387/47104000000000000000) := imul_nn (5043662240299147725297/94208000000000000000) (2524563275012873943387/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3430969/1048576) (3492295/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6761/2048) (30663/1048576) (by norm_num) hx12
  have hc12r : (-9919282479/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9822070511/10000000000) := cos_encl2 _ (6761/2048) (isub (-9919282479/10000000000) (-9822070511/10000000000) (imul_py (-1234098389/1250000000) (-4934282939/5000000000) pt93.1 hd12.1 (by norm_num)) (imul_nx (-46495367/10000000000) (46495367/10000000000) pt93.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1878697163/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1300607079/10000000000) := sin_encl2 _ (6761/2048) (iadd (-1878697163/10000000000) (-1300607079/10000000000) (imul_py (-49687251/312500000) (-158931221/1000000000) pt93.2 hd12.1 (by norm_num)) (imul_nx (-288705131/10000000000) (288705131/10000000000) pt93.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9919282479/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9822070511/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1878697163/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1300607079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-357931491/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2727406977/10000000000) := imul_px (-357931491/1250000000) (-2727406977/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-542333483/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-72230897/2000000000) := imul_px (-542333483/10000000000) (-72230897/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (34021341/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (150245567/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-1228566943/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-772636637/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (5206126444875569541681/94208000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (260588338425817292037/4710400000000000000) := imul_nn (5206126444875569541681/94208000000000000000) (260588338425817292037/4710400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5238993/1048576) (5302063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (5147/1024) (31535/1048576) (by norm_num) hx13
  have hc13r : (350126569/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3374486623/10000000000) := cos_encl2 _ (5147/1024) (isub (350126569/1250000000) (3374486623/10000000000) (imul_nn (192940703/625000000) (3088447927/10000000000) pt94.1 hd13.1 (by norm_num)) (imul_nx (-35754837/1250000000) (35754837/1250000000) pt94.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9604006861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9413940973/10000000000) := sin_encl2 _ (5147/1024) (iadd (-9604006861/10000000000) (-9413940973/10000000000) (imul_py (-2377781127/2500000000) (-4753411663/5000000000) pt94.2 hd13.1 (by norm_num)) (imul_px (-92882353/10000000000) (92882353/10000000000) pt94.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (350126569/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3374486623/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9604006861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9413940973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (746341781/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (935914699/10000000000) := imul_nn (746341781/10000000000) (935914699/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-106546947/400000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1254192429/5000000000) := imul_px (-106546947/400000000) (-1254192429/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (1290683237/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (3339843771/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-7577941447/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-2799465703/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (66956810050093099701/1177600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (335146755692437021221/5888000000000000000) := imul_nn (66956810050093099701/1177600000000000000) (335146755692437021221/5888000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (325049/1048576) (389703/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (349/1024) (32327/1048576) (by norm_num) hx14
  have hc14r : (931727837/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9527858403/10000000000) := cos_encl2 _ (349/1024) (isub (931727837/1000000000) (9527858403/10000000000) (imul_nn (376813157/400000000) (1178100981/1250000000) pt95.1 hd14.1 (by norm_num)) (imul_px (-20610111/2000000000) (20610111/2000000000) pt95.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (1525226693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (227072799/625000000) := sin_encl2 _ (349/1024) (iadd (1525226693/5000000000) (227072799/625000000) (imul_nn (3341014837/10000000000) (3342603333/10000000000) pt95.2 hd14.1 (by norm_num)) (imul_px (-290561451/10000000000) (290561451/10000000000) pt95.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (931727837/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (9527858403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (1525226693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (227072799/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (238955263/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1273214321/5000000000) := imul_nn (238955263/1000000000) (1273214321/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (78233349/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (60687791/625000000) := imul_nn (78233349/1000000000) (60687791/625000000) hp14 hs14 (by norm_num)
  have hS14 : (3680235867/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (5886272413/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-6795607957/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-18511707/40000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (5496580946129070672849/94208000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (10747140524462923581/184000000000000000) := imul_nn (5496580946129070672849/94208000000000000000) (10747140524462923581/184000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (1883753/1048576) (1950103/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (117/64) (33175/1048576) (by norm_num) hx15
  have hc15r : (-2850944993/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-559435791/2500000000) := cos_encl2 _ (117/64) (isub (-2850944993/10000000000) (-559435791/2500000000) (imul_py (-2544980943/10000000000) (-1271853607/5000000000) pt96.1 hd15.1 (by norm_num)) (imul_px (-6119281/200000000) (6119281/200000000) pt96.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (9360717/9765625) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9751251233/10000000000) := sin_encl2 _ (117/64) (iadd (9360717/9765625) (9751251233/10000000000) (imul_nn (4832946343/5000000000) (1934146551/2000000000) pt96.2 hd15.1 (by norm_num)) (imul_nx (-40259239/5000000000) (40259239/5000000000) pt96.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-2850944993/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-559435791/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (9360717/9765625) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (9751251233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-588889/8000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-553844639/10000000000) := imul_px (-588889/8000000) (-553844639/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (2372393851/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (251776367/1000000000) := imul_nn (2372393851/10000000000) (251776367/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (2944124617/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2666213887/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-2211607053/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-52754077/250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (2813788004356950072699/47104000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (704209116414728737071/11776000000000000000) := imul_nn (2813788004356950072699/47104000000000000000) (704209116414728737071/11776000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (1670783/524288) (1704833/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (6593/2048) (17025/524288) (by norm_num) hx16
  have hc16r : (-9995059161/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-496971311/500000000) := cos_encl2 _ (6593/2048) (isub (-9995059161/10000000000) (-496971311/500000000) (imul_py (-398794837/400000000) (-1245576807/1250000000) pt97.1 hd16.1 (by norm_num)) (imul_nx (-6297059/2500000000) (6297059/2500000000) pt97.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-1099424059/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-225759811/5000000000) := sin_encl2 _ (6593/2048) (iadd (-1099424059/10000000000) (-225759811/5000000000) (imul_py (-775676323/10000000000) (-387633679/5000000000) pt97.2 hd16.1 (by norm_num)) (imul_nx (-40468467/1250000000) (40468467/1250000000) pt97.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-9995059161/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-496971311/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-1099424059/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-225759811/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-1249382991/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2379505443/10000000000) := imul_px (-1249382991/5000000000) (-2379505443/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-137428073/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-54047053/5000000000) := imul_px (-137428073/5000000000) (-54047053/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (89071727/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (2952922331/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-1174517563/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-1109128593/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (1437656738870632686861/23552000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (2878428595814918434449/47104000000000000000) := imul_nn (1437656738870632686861/23552000000000000000) (2878428595814918434449/47104000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 9 (4711395/1048576) (4781085/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4635/1024) (34845/1048576) (by norm_num) hx17
  have hc17r : (-435216543/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95119499/625000000) := cos_encl2 _ (4635/1024) (isub (-435216543/2000000000) (-95119499/625000000) (imul_py (-924753973/5000000000) (-1848486753/10000000000) pt98.1 hd17.1 (by norm_num)) (imul_nx (-326574769/10000000000) (326574769/10000000000) pt98.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (-4944469209/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9760591059/10000000000) := sin_encl2 _ (4635/1024) (iadd (-4944469209/5000000000) (-9760591059/10000000000) (imul_py (-9827477823/10000000000) (-4911025827/5000000000) pt98.2 hd17.1 (by norm_num)) (imul_nx (-12292119/2000000000) (12292119/2000000000) pt98.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-435216543/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-95119499/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (-4944469209/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9760591059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-527777897/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-353133553/10000000000) := imul_px (-527777897/10000000000) (-353133553/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-1199210647/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-2264777619/10000000000) := imul_px (-1199210647/5000000000) (-2264777619/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-41209631/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1299894389/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (-3548245773/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (-896606961/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (-1299894389/10000000000) (41209631/10000000000) hM hS17 (by norm_num)
  have e2 := imul_px (-76530065967/5000000000) (-19317469687/2000000000) hT hI17 (by norm_num)
  have e3 := icmul (-8972224249/10000000000) (-6003270401/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (-40833062643/2500000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (-20509881841/2000000000) := iadd (-40833062643/2500000000) (-20509881841/2000000000) (iadd (-154360026323/10000000000) (-24136534701/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-222206689/1250000000) (56073344241/10000000000) hT hS17 (by norm_num)
  have f2 := imul_nx (2171469983/10000000000) (3548245773/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (-20386580999/5000000000) (-38501219523/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (16587660119/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (2958594883/312500000) := isub (16587660119/5000000000) (2958594883/312500000) (isub (-1065179857/2000000000) (26950937129/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (21381133/1250000000) (263888949/10000000000) hM hr17 (by norm_num)
  have u2 := imul_px (-10346033031/2000000000) (-12198704367/2500000000) hT hi17 (by norm_num)
  have hY := iadd (-51559116091/10000000000) (-48530928519/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-11383336967/10000000000) (-7608291037/10000000000) hT hr17 (by norm_num)
  have v2 := imul_nx (1097001659/10000000000) (1199210647/10000000000) hM hi17 (by norm_num)
  have hYI := isub (-6291273807/5000000000) (-1088161587/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-31/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-145454589363/312500000) (-2322163534913/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (421258263/625000000) hT h2s (by norm_num)
  have g1 := imul_nx (82003385973/5000000000) (122828347653/5000000000) hw hr17 (by norm_num)
  have g2 := imul_px (-808283831/5000000000) (0) hwi hi17 (by norm_num)
  have hZ := iadd (40597551071/2500000000) (122828347653/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-355729281/10000000000) (0) hwi hr17 (by norm_num)
  have g4 := imul_nx (210367360061/2000000000) (1116356430203/10000000000) hw hi17 (by norm_num)
  have hZI := isub (-279178039871/2500000000) (-210367360061/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-1382707559/100000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (-9445706459/1250000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8013471843/2500000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (95810247317/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9445706459/1250000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_neg (d := (9445706459/1250000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (8013471843/2500000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (1/2) (33/64) (1015959/47104) (4069075/16777216) (9445706459/1250000000) (8013471843/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (2029719/94208) ≤ t) (h4 : t ≤ (1015959/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2029719/94208) ≤ t ∧ t ≤ (1015959/47104) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp51 rp52 h1 h2
  have hx2r : (703447001088530668533/47104000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (352104558207702174903/23552000000000000000) := imul_nn (703447001088530668533/47104000000000000000) (352104558207702174903/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (620561/262144) (624879/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (4865/2048) (2159/262144) (by norm_num) hx2
  have hc2r : (-7263273441/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3574412069/5000000000) := cos_encl2 _ (4865/2048) (isub (-7263273441/10000000000) (-3574412069/5000000000) (imul_py (-720617099/1000000000) (-7205926589/10000000000) pt83.1 hd2.1 (by norm_num)) (imul_px (-57102451/10000000000) (57102451/10000000000) pt83.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (859218479/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6992682039/10000000000) := sin_encl2 _ (4865/2048) (iadd (859218479/1250000000) (6992682039/10000000000) (imul_nn (3466548681/5000000000) (6933332509/10000000000) pt83.2 hd2.1 (by norm_num)) (imul_nx (-5934953/1000000000) (5934953/1000000000) pt83.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7263273441/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3574412069/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (859218479/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6992682039/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2540293609/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1236665779/2500000000) := imul_px (-2540293609/5000000000) (-1236665779/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (1189080687/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (978262247/2000000000) := imul_nn (1189080687/2500000000) (978262247/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (2459706391/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1263334221/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1189080687/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (978262247/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp53 rp54 h1 h2
  have hx3r : (1114937117970627931491/47104000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1116145042183867555041/47104000000000000000) := imul_nn (1114937117970627931491/47104000000000000000) (1116145042183867555041/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5054275/1048576) (5081277/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4949/1024) (13501/1048576) (by norm_num) hx3
  have hc3r : (1075345843/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1331085741/10000000000) := cos_encl2 _ (4949/1024) (isub (1075345843/10000000000) (1331085741/10000000000) (imul_nn (601582961/5000000000) (601632831/5000000000) pt84.1 hd3.1 (by norm_num)) (imul_nx (-127820079/10000000000) (127820079/10000000000) pt84.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9942836357/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4955514023/5000000000) := sin_encl2 _ (4949/1024) (iadd (-9942836357/10000000000) (-4955514023/5000000000) (imul_py (-9927343641/10000000000) (-4963260381/5000000000) pt84.2 hd3.1 (by norm_num)) (imul_px (-3873179/2500000000) (3873179/2500000000) pt84.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1075345843/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1331085741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9942836357/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4955514023/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (299948981/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (377711761/5000000000) := imul_nn (299948981/5000000000) (377711761/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2821400691/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1382254269/2500000000) := imul_px (-2821400691/5000000000) (-1382254269/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (689913843/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2904380203/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-443239317/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-637705841/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4r : (1406894002178005156401/47104000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (70420911641495326401/2355200000000000000) := imul_nn (1406894002178005156401/47104000000000000000) (70420911641495326401/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (4965091/1048576) (4999453/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9731/2048) (17181/1048576) (by norm_num) hx4
  have hc4r : (4537621/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (277192453/5000000000) := cos_encl2 _ (9731/2048) (isub (4537621/200000000) (277192453/5000000000) (imul_nn (390606757/10000000000) (390659199/10000000000) pt85.1 hd4.1 (by norm_num)) (imul_nx (-163725707/10000000000) (163725707/10000000000) pt85.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4999383669/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9984624043/10000000000) := sin_encl2 _ (9731/2048) (iadd (-4999383669/5000000000) (-9984624043/10000000000) (imul_py (-2498091589/2500000000) (-399641001/400000000) pt85.2 hd4.1 (by norm_num)) (imul_px (-3200491/5000000000) (3200491/5000000000) pt85.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4537621/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (277192453/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4999383669/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9984624043/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (13578873/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (67813219/2500000000) := imul_nn (13578873/1250000000) (67813219/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-4892258719/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4780652857/10000000000) := imul_px (-4892258719/10000000000) (-4780652857/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (175873179/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3040006641/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5778737353/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2709179349/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5r : (3266706710185935290073/94208000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (163512293207954000541/4710400000000000000) := imul_nn (3266706710185935290073/94208000000000000000) (163512293207954000541/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3417857/1048576) (3457279/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3357/1024) (19711/1048576) (by norm_num) hx5
  have hc5r : (-9932295153/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4939650531/5000000000) := cos_encl2 _ (3357/1024) (isub (-9932295153/10000000000) (-4939650531/5000000000) (imul_py (-619167079/625000000) (-9904922951/10000000000) pt86.1 hd5.1 (by norm_num)) (imul_nx (-25621889/10000000000) (25621889/10000000000) pt86.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-154924489/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294138817/2500000000) := sin_encl2 _ (3357/1024) (iadd (-154924489/1000000000) (-294138817/2500000000) (imul_py (-1363020489/10000000000) (-1362779669/10000000000) pt86.2 hd5.1 (by norm_num)) (imul_nx (-186224401/10000000000) (186224401/10000000000) pt86.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9932295153/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4939650531/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-154924489/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-294138817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4331550347/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4201440643/10000000000) := imul_px (-4331550347/10000000000) (-4201440643/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-675637619/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-125090507/2500000000) := imul_px (-675637619/10000000000) (-125090507/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (1296391381/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1878572639/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1613593743/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-2959360363/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp59 rp60 h1 h2
  have hx6r : (3636768238120202808999/94208000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (364070831719673946651/9420800000000000000) := imul_nn (3636768238120202808999/94208000000000000000) (364070831719673946651/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (948189/1048576) (992291/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1895/2048) (22051/1048576) (by norm_num) hx6
  have hc6r : (1169338579/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3091994381/5000000000) := cos_encl2 _ (1895/2048) (isub (1169338579/2000000000) (3091994381/5000000000) (imul_nn (60146757/100000000) (6016005957/10000000000) pt87.1 hd6.1 (by norm_num)) (imul_px (-33596561/2000000000) (33596561/2000000000) pt87.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (31438763/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2028620977/2500000000) := sin_encl2 _ (1895/2048) (iadd (31438763/40000000) (2028620977/2500000000) (imul_nn (7986204181/10000000000) (7987970477/10000000000) pt87.2 hd6.1 (by norm_num)) (imul_px (-126513431/10000000000) (126513431/10000000000) pt87.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1169338579/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3091994381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (31438763/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2028620977/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1128462891/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (245490467/1000000000) := imul_nn (1128462891/5000000000) (245490467/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (379247273/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (805316973/2500000000) := imul_nn (379247273/1250000000) (805316973/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (3553317163/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4333477309/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-855099197/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1348726417/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp61 rp62 h1 h2
  have hx7r : (3949650801828505089501/94208000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (494241232281247989909/11776000000000000000) := imul_nn (3949650801828505089501/94208000000000000000) (494241232281247989909/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2215471/524288) (2239441/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (8701/2048) (11985/524288) (by norm_num) hx7
  have hc7r : (-4678421459/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1067092547/2500000000) := cos_encl2 _ (8701/2048) (isub (-4678421459/10000000000) (-1067092547/2500000000) (imul_py (-894796061/2000000000) (-2236405671/5000000000) pt88.1 hd7.1 (by norm_num)) (imul_nx (-102220577/5000000000) (102220577/5000000000) pt88.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-452281139/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1104842437/1250000000) := sin_encl2 _ (8701/2048) (iadd (-452281139/500000000) (-1104842437/1250000000) (imul_py (-4471674749/5000000000) (-4470506389/5000000000) pt88.2 hd7.1 (by norm_num)) (imul_nx (-51136641/5000000000) (51136641/5000000000) pt88.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4678421459/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1067092547/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-452281139/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1104842437/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1715322803/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-75905551/500000000) := imul_px (-1715322803/10000000000) (-75905551/500000000) hp7 hc7 (by norm_num)
  have hi7 : (-3316538101/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1571816319/5000000000) := imul_px (-3316538101/10000000000) (-1571816319/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (45949859/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2815366289/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6736934889/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-182533921/312500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp63 rp64 h1 h2
  have hx8r : (4220682006534957258819/94208000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2112627349244409722193/47104000000000000000) := imul_nn (4220682006534957258819/94208000000000000000) (2112627349244409722193/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (859239/1048576) (910233/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (27/32) (25497/1048576) (by norm_num) hx8
  have hc8r : (6463018791/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6828330809/10000000000) := cos_encl2 _ (27/32) (isub (6463018791/10000000000) (6828330809/10000000000) (imul_nn (1661173081/2500000000) (1661664319/2500000000) pt89.1 hd8.1 (by norm_num)) (imul_px (-181673533/10000000000) (181673533/10000000000) pt89.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (7307580851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (954128457/1250000000) := sin_encl2 _ (27/32) (iadd (7307580851/10000000000) (954128457/1250000000) (imul_nn (7469199867/10000000000) (2918519/3906250) pt89.2 hd8.1 (by norm_num)) (imul_px (-20202377/1250000000) (20202377/1250000000) pt89.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (6463018791/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (6828330809/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (7307580851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (954128457/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (85650257/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2337001439/10000000000) := imul_nn (85650257/400000000) (2337001439/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1210533727/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (52248191/200000000) := imul_nn (1210533727/5000000000) (52248191/200000000) hp8 hs8 (by norm_num)
  have hS8 : (795850157/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (322022983/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-863173487/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1614337961/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp65 rp66 h1 h2
  have hx9r : (1114937117971098826299/23552000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2232290084366833954449/47104000000000000000) := imul_nn (1114937117971098826299/23552000000000000000) (2232290084366833954449/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3520153/1048576) (3574119/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (433/128) (26983/1048576) (by norm_num) hx9
  have hc9r : (-488597289/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-602861561/625000000) := cos_encl2 _ (433/128) (isub (-488597289/500000000) (-602861561/625000000) (imul_py (-2427618229/2500000000) (-121340723/125000000) pt90.1 hd9.1 (by norm_num)) (imul_nx (-1921027/312500000) (1921027/312500000) pt90.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-659688217/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-53455071/250000000) := sin_encl2 _ (433/128) (iadd (-659688217/2500000000) (-53455071/250000000) (imul_py (-95554933/400000000) (-2388082383/10000000000) pt90.2 hd9.1 (by norm_num)) (imul_nx (-249879543/10000000000) (249879543/10000000000) pt90.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-488597289/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-602861561/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-659688217/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-53455071/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-786846433/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1500949219/5000000000) := imul_px (-786846433/2500000000) (-1500949219/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-849899633/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-26617503/400000000) := imul_px (-849899633/10000000000) (-26617503/400000000) hp9 hs9 (by norm_num)
  have hS9 : (831865053/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (215046929/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1291441767/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3894113497/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp67 rp68 h1 h2
  have hx10r : (467360071236488223609/9420800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (50855044532479222077/1024000000000000000) := imul_nn (467360071236488223609/9420800000000000000) (50855044532479222077/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2950051/524288) (2978397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (11579/2048) (14173/524288) (by norm_num) hx10
  have hc10r : (61889573/78125000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8243072029/10000000000) := cos_encl2 _ (11579/2048) (isub (61889573/78125000) (8243072029/10000000000) (imul_nn (8080991799/10000000000) (4041972787/5000000000) pt91.1 hd10.1 (by norm_num)) (imul_nx (-31825291/2000000000) (31825291/2000000000) pt91.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1220988443/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5665727181/10000000000) := sin_encl2 _ (11579/2048) (iadd (-1220988443/2000000000) (-5665727181/10000000000) (imul_py (-5886410109/10000000000) (-5884259287/10000000000) pt91.2 hd10.1 (by norm_num)) (imul_px (-109266053/5000000000) (109266053/5000000000) pt91.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (61889573/78125000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8243072029/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1220988443/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-5665727181/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (582796863/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (100582933/400000000) := imul_nn (582796863/2500000000) (100582933/400000000) hp10 hc10 (by norm_num)
  have hi10 : (-465582637/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-1667267939/10000000000) := imul_px (-465582637/2500000000) (-1667267939/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (632610501/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (933008523/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-439256101/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1390345359/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp69 rp70 h1 h2
  have hx11r : (2433526797603567470523/47104000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2436163283457866438217/47104000000000000000) := imul_nn (2433526797603567470523/47104000000000000000) (2436163283457866438217/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (732555/524288) (761973/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (2919/2048) (14709/524288) (by norm_num) hx11
  have hc11r : (292936733/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (345498441/2000000000) := cos_encl2 _ (2919/2048) (isub (292936733/2500000000) (345498441/2000000000) (imul_nn (289866853/2000000000) (181238109/1250000000) pt92.1 hd11.1 (by norm_num)) (imul_px (-277587333/10000000000) (277587333/10000000000) pt92.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (615609953/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (198700157/200000000) := sin_encl2 _ (2919/2048) (iadd (615609953/625000000) (198700157/200000000) (imul_nn (9890436607/10000000000) (9894330491/10000000000) pt92.2 hd11.1 (by norm_num)) (imul_px (-40677359/10000000000) (40677359/10000000000) pt92.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (292936733/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (345498441/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (615609953/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (198700157/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (327788509/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (250852383/5000000000) := imul_nn (327788509/10000000000) (250852383/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1377702733/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (577072449/2000000000) := imul_nn (1377702733/5000000000) (577072449/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1745420507/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5166747381/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-85453843/200000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2676019191/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp71 rp72 h1 h2
  have hx12r : (5043662240299147725297/94208000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2524563275012873943387/47104000000000000000) := imul_nn (5043662240299147725297/94208000000000000000) (2524563275012873943387/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3430969/1048576) (3492295/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6761/2048) (30663/1048576) (by norm_num) hx12
  have hc12r : (-9919282479/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9822070511/10000000000) := cos_encl2 _ (6761/2048) (isub (-9919282479/10000000000) (-9822070511/10000000000) (imul_py (-1234098389/1250000000) (-4934282939/5000000000) pt93.1 hd12.1 (by norm_num)) (imul_nx (-46495367/10000000000) (46495367/10000000000) pt93.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1878697163/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1300607079/10000000000) := sin_encl2 _ (6761/2048) (iadd (-1878697163/10000000000) (-1300607079/10000000000) (imul_py (-49687251/312500000) (-158931221/1000000000) pt93.2 hd12.1 (by norm_num)) (imul_nx (-288705131/10000000000) (288705131/10000000000) pt93.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9919282479/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9822070511/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1878697163/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1300607079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-344300487/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-655885093/2500000000) := imul_px (-344300487/1250000000) (-655885093/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-10433599/200000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-173700401/5000000000) := imul_px (-10433599/200000000) (-173700401/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (368218559/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2543207009/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-47943721/100000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-3023419993/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13r : (5206126444875569541681/94208000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (260588338425817292037/4710400000000000000) := imul_nn (5206126444875569541681/94208000000000000000) (260588338425817292037/4710400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5238993/1048576) (5302063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (5147/1024) (31535/1048576) (by norm_num) hx13
  have hc13r : (350126569/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3374486623/10000000000) := cos_encl2 _ (5147/1024) (isub (350126569/1250000000) (3374486623/10000000000) (imul_nn (192940703/625000000) (3088447927/10000000000) pt94.1 hd13.1 (by norm_num)) (imul_nx (-35754837/1250000000) (35754837/1250000000) pt94.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9604006861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9413940973/10000000000) := sin_encl2 _ (5147/1024) (iadd (-9604006861/10000000000) (-9413940973/10000000000) (imul_py (-2377781127/2500000000) (-4753411663/5000000000) pt94.2 hd13.1 (by norm_num)) (imul_px (-92882353/10000000000) (92882353/10000000000) pt94.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (350126569/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3374486623/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9604006861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9413940973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (717021933/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (56196713/625000000) := imul_nn (717021933/10000000000) (56196713/625000000) hp13 hc13 (by norm_num)
  have hi13 : (-255903159/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1204921797/5000000000) := imul_px (-255903159/1000000000) (-1204921797/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (1453459051/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (3442354417/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-735340369/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-5433263587/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp75 rp76 h1 h2
  have hx14r : (66956810050093099701/1177600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (335146755692437021221/5888000000000000000) := imul_nn (66956810050093099701/1177600000000000000) (335146755692437021221/5888000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (325049/1048576) (389703/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (349/1024) (32327/1048576) (by norm_num) hx14
  have hc14r : (931727837/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9527858403/10000000000) := cos_encl2 _ (349/1024) (isub (931727837/1000000000) (9527858403/10000000000) (imul_nn (376813157/400000000) (1178100981/1250000000) pt95.1 hd14.1 (by norm_num)) (imul_px (-20610111/2000000000) (20610111/2000000000) pt95.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (1525226693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (227072799/625000000) := sin_encl2 _ (349/1024) (iadd (1525226693/5000000000) (227072799/625000000) (imul_nn (3341014837/10000000000) (3342603333/10000000000) pt95.2 hd14.1 (by norm_num)) (imul_px (-290561451/10000000000) (290561451/10000000000) pt95.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (931727837/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (9527858403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (1525226693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (227072799/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (2293022271/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (2443561807/10000000000) := imul_nn (2293022271/10000000000) (2443561807/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (150145939/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (186355891/2000000000) := imul_nn (150145939/2000000000) (186355891/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (1873240661/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (91967441/156250000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1320534799/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1125371033/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp77 rp78 h1 h2
  have hx15r : (5496580946129070672849/94208000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (10747140524462923581/184000000000000000) := imul_nn (5496580946129070672849/94208000000000000000) (10747140524462923581/184000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (1883753/1048576) (1950103/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (117/64) (33175/1048576) (by norm_num) hx15
  have hc15r : (-2850944993/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-559435791/2500000000) := cos_encl2 _ (117/64) (isub (-2850944993/10000000000) (-559435791/2500000000) (imul_py (-2544980943/10000000000) (-1271853607/5000000000) pt96.1 hd15.1 (by norm_num)) (imul_px (-6119281/200000000) (6119281/200000000) pt96.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (9360717/9765625) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9751251233/10000000000) := sin_encl2 _ (117/64) (iadd (9360717/9765625) (9751251233/10000000000) (imul_nn (4832946343/5000000000) (1934146551/2000000000) pt96.2 hd15.1 (by norm_num)) (imul_nx (-40259239/5000000000) (40259239/5000000000) pt96.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-2850944993/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-559435791/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (9360717/9765625) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (9751251233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-705613821/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-530898497/10000000000) := imul_px (-705613821/10000000000) (-530898497/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (2274104037/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2413451559/10000000000) := imul_nn (2274104037/10000000000) (2413451559/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (3040867501/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (5355017727/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-2164284979/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-2088032573/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp79 rp80 h1 h2
  have hx16r : (2813788004356950072699/47104000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (704209116414728737071/11776000000000000000) := imul_nn (2813788004356950072699/47104000000000000000) (704209116414728737071/11776000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (1670783/524288) (1704833/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (6593/2048) (17025/524288) (by norm_num) hx16
  have hc16r : (-9995059161/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-496971311/500000000) := cos_encl2 _ (6593/2048) (isub (-9995059161/10000000000) (-496971311/500000000) (imul_py (-398794837/400000000) (-1245576807/1250000000) pt97.1 hd16.1 (by norm_num)) (imul_nx (-6297059/2500000000) (6297059/2500000000) pt97.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-1099424059/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-225759811/5000000000) := sin_encl2 _ (6593/2048) (iadd (-1099424059/10000000000) (-225759811/5000000000) (imul_py (-775676323/10000000000) (-387633679/5000000000) pt97.2 hd16.1 (by norm_num)) (imul_nx (-40468467/1250000000) (40468467/1250000000) pt97.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-9995059161/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-496971311/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-1099424059/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-225759811/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-2392826987/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-569655473/2500000000) := imul_px (-2392826987/10000000000) (-569655473/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (-263203201/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-12938907/1250000000) := imul_px (-263203201/10000000000) (-12938907/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (324020257/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (615279167/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-4591773159/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-2191543829/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1490129233/10000000000) (-30376899/1000000000) hM hS16 (by norm_num)
  have e2 := imul_px (-99037306107/10000000000) (-47216989523/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-2392826987/625000000) (-569655473/156250000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (-34703166783/2500000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (-16795741757/2000000000) := iadd (-34703166783/2500000000) (-16795741757/2000000000) (iadd (-5026371767/500000000) (-47520758513/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3490521357/2500000000) (33176503441/5000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (1027286169/10000000000) (556035031/2500000000) hM hI16 (by norm_num)
  have f3 := icmul (-263203201/625000000) (-12938907/78125000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (66970627/50000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (69536971929/10000000000) := isub (66970627/50000000) (69536971929/10000000000) (isub (1467243163/1250000000) (65325720713/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1068104011/10000000000) (289756393/2500000000) hM hr16 (by norm_num)
  have u2 := imul_px (-5676877991/10000000000) (-557539601/2500000000) hT hi16 (by norm_num)
  have hY := iadd (-230438699/500000000) (-33472901/312500000) u1 u2 (by norm_num)
  have v1 := imul_px (-2064380191/400000000) (-12273273363/2500000000) hT hr16 (by norm_num)
  have v2 := imul_nx (48520901/10000000000) (127489051/10000000000) hM hi16 (by norm_num)
  have hYI := isub (-25868496913/5000000000) (-49141614353/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1163635494201/2500000000) (-4644322187013/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3366418921/5000000000) (2696052883/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (529132710441/5000000000) (1113751365423/10000000000) hw hr16 (by norm_num)
  have g2 := imul_px (-2838439/80000000) (-1393849/200000000) hwi hi16 (by norm_num)
  have hZ := iadd (1057910616007/10000000000) (1113681672973/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3225594049/10000000000) (-153415917/1000000000) hwi hr16 (by norm_num)
  have g4 := imul_nx (12018490571/2500000000) (122509034749/10000000000) hw hi16 (by norm_num)
  have hZI := isub (-62867314399/5000000000) (-24804060727/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-132767149591/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (-37936948207/5000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (37310064717/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (9514709321/1000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (37936948207/5000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_neg (d := (37936948207/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (37310064717/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (33/64) (17/32) (1015959/47104) (2008241/8388608) (37936948207/5000000000) (37310064717/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (495/23) ≤ t) (h4 : t ≤ (2029719/94208)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (495/23) ≤ t ∧ t ≤ (2029719/94208) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp99 rp100 h1 h2
  have hx2r : (34310785437671193/2300000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (703447001090377712823/47104000000000000000) := imul_nn (34310785437671193/2300000000000000) (703447001090377712823/47104000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2465417/1048576) (2482551/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (151/64) (8567/1048576) (by norm_num) hx2
  have hc2r : (-1430221821/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3517848683/5000000000) := cos_encl2 _ (151/64) (isub (-1430221821/2000000000) (-3517848683/5000000000) (imul_py (-7093521611/10000000000) (-354664243/500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-28793747/5000000000) (28793747/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (6990352257/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1421299493/2000000000) := sin_encl2 _ (151/64) (iadd (6990352257/10000000000) (1421299493/2000000000) (imul_nn (1762076809/2500000000) (3524271243/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-57954979/10000000000) (57954979/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1430221821/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3517848683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (6990352257/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1421299493/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2474123171/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4815942247/10000000000) := imul_px (-2474123171/5000000000) (-4815942247/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4784903473/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (491737709/1000000000) := imul_nn (4784903473/10000000000) (491737709/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (2525876829/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5184057753/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4784903473/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (491737709/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp101 rp102 h1 h2
  have hx3r : (54381308289025311/2300000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2229874235944951981281/94208000000000000000) := imul_nn (54381308289025311/2300000000000000) (2229874235944951981281/94208000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2513499/524288) (2527141/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (9845/2048) (6821/524288) (by norm_num) hx3
  have hc3r : (5102411/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (53774973/500000000) := cos_encl2 _ (9845/2048) (isub (5102411/62500000) (53774973/500000000) (imul_nn (47295129/500000000) (11824783/125000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-6475841/500000000) (6475841/500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2491865637/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4971002761/5000000000) := sin_encl2 _ (9845/2048) (iadd (-2491865637/2500000000) (-4971002761/5000000000) (imul_py (-995515529/1000000000) (-497715639/500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6153629/5000000000) (6153629/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (5102411/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (53774973/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2491865637/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4971002761/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (447681997/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (599983981/10000000000) := imul_nn (447681997/10000000000) (599983981/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5560502889/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-5451904123/10000000000) := imul_px (-5560502889/10000000000) (-5451904123/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1099887131/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2892020867/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-96949927/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-534527033/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp103 rp104 h1 h2
  have hx4r : (68621570875388421/2300000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (140689400217985423041/4710400000000000000) := imul_nn (68621570875388421/2300000000000000) (140689400217985423041/4710400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (4930835/1048576) (4965101/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (151/32) (17133/1048576) (by norm_num) hx4
  have hc4r : (-2494711/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (226999483/10000000000) := cos_encl2 _ (151/32) (isub (-2494711/250000000) (226999483/10000000000) (imul_nn (2544051/400000000) (7951221/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-32677943/2000000000) (32677943/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2500209257/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999742351/1000000000) := sin_encl2 _ (151/32) (iadd (-2500209257/2500000000) (-999742351/1000000000) (imul_py (-1249974711/1250000000) (-199969257/200000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-51967/500000000) (51967/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2494711/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (226999483/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2500209257/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-999742351/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-11944721/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (108687759/10000000000) := imul_px (-11944721/2500000000) (108687759/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-59855233/125000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-234210511/500000000) := imul_px (-59855233/125000000) (-234210511/500000000) hp4 hs4 (by norm_num)
  have hS4 : (5451656771/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5892729493/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-695502257/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5218737253/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp105 rp106 h1 h2
  have hx5r : (159334353330883533/4600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (326670671018963546781/9420800000000000000) := imul_nn (159334353330883533/4600000000000000) (326670671018963546781/9420800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3378401/1048576) (3417887/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6637/2048) (19743/1048576) (by norm_num) hx5
  have hc5r : (-2492385117/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9930508563/10000000000) := cos_encl2 _ (6637/2048) (isub (-2492385117/2500000000) (-9930508563/10000000000) (imul_py (-2487726609/2500000000) (-1989828519/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1164627/625000000) (1164627/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-73564803/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-401071143/5000000000) := sin_encl2 _ (6637/2048) (iadd (-73564803/625000000) (-401071143/5000000000) (imul_py (-6185483/62500000) (-494750927/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-11709973/625000000) (11709973/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2492385117/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9930508563/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-73564803/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-401071143/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4239820369/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2059169533/5000000000) := imul_px (-4239820369/10000000000) (-2059169533/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-100113437/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-332661101/10000000000) := imul_px (-100113437/2000000000) (-332661101/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (605918201/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1774390427/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-6064585241/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-2775699177/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp107 rp108 h1 h2
  have hx6r : (177384187453484979/4600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (727353647624781003291/18841600000000000000) := imul_nn (177384187453484979/4600000000000000) (727353647624781003291/18841600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (113071/131072) (118609/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (905/1024) (2769/131072) (by norm_num) hx6
  have hc6r : (386094573/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6505595551/10000000000) := cos_encl2 _ (905/1024) (isub (386094573/625000000) (6505595551/10000000000) (imul_nn (3170423361/5000000000) (6342261997/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-81666777/5000000000) (81666777/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1519152973/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (983182597/1250000000) := sin_encl2 _ (905/1024) (iadd (1519152973/2000000000) (983182597/1250000000) (imul_nn (3864875091/5000000000) (7731475459/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-133985317/10000000000) (133985317/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (386094573/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6505595551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1519152973/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (983182597/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1159396629/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2511275679/10000000000) := imul_nn (1159396629/5000000000) (2511275679/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (570229731/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (151810393/500000000) := imul_nn (570229731/2000000000) (151810393/500000000) hp6 hs6 (by norm_num)
  have hS6 : (176531483/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2142833053/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1606718293/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1257595247/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7r : (192645104756383521/4600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (987412700458052331669/23552000000000000000) := imul_nn (192645104756383521/4600000000000000) (987412700458052331669/23552000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2191657/524288) (2215639/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (269/64) (11991/524288) (by norm_num) hx7
  have hc7r : (-20300141/40000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1168596199/2500000000) := cos_encl2 _ (269/64) (isub (-20300141/40000000) (-1168596199/2500000000) (imul_py (-4875347577/10000000000) (-4874072469/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-199687673/10000000000) (199687673/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-8842539953/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8617248101/10000000000) := sin_encl2 _ (269/64) (iadd (-8842539953/10000000000) (-8617248101/10000000000) (imul_py (-8731035793/10000000000) (-8728752261/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-696901/62500000) (696901/62500000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-20300141/40000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1168596199/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-8842539953/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-8617248101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-902507639/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1612728641/10000000000) := imul_px (-902507639/5000000000) (-1612728641/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-628997393/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2973072057/10000000000) := imul_px (-628997393/2000000000) (-2973072057/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (862807191/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (534587493/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6358423551/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5488262551/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp111 rp112 h1 h2
  have hx8r : (205864712626211199/4600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (4220682006538663525713/94208000000000000000) := imul_nn (205864712626211199/4600000000000000) (4220682006538663525713/94208000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (808343/1048576) (859753/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1629/2048) (25705/1048576) (by norm_num) hx8
  have hc8r : (6822747491/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7174987453/10000000000) := cos_encl2 _ (1629/2048) (isub (6822747491/10000000000) (7174987453/10000000000) (imul_nn (1749453957/2500000000) (1749979779/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-175068337/10000000000) (175068337/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3483882237/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7313105117/10000000000) := sin_encl2 _ (1629/2048) (iadd (3483882237/5000000000) (7313105117/10000000000) (imul_nn (178484047/250000000) (7141507711/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-85798703/5000000000) (85798703/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (6822747491/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7174987453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3483882237/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7313105117/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (218817339/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (594285051/2500000000) := imul_nn (218817339/1000000000) (594285051/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (2234682851/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2422899873/10000000000) := imul_nn (2234682851/10000000000) (2422899873/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (978446943/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5050077669/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-41237407/100000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1532681339/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp113 rp114 h1 h2
  have hx9r : (54381308289048279/1150000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (4459748471888103601809/94208000000000000000) := imul_nn (54381308289048279/1150000000000000) (4459748471888103601809/94208000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1733187/524288) (1760189/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (6823/2048) (13501/524288) (by norm_num) hx9
  have hc9r : (-9868756879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-610516219/625000000) := cos_encl2 _ (6823/2048) (isub (-9868756879/10000000000) (-610516219/625000000) (imul_py (-4910068087/5000000000) (-9816880209/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-9724141/2000000000) (9724141/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2140980487/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-65383823/400000000) := sin_encl2 _ (6823/2048) (iadd (-2140980487/10000000000) (-65383823/400000000) (imul_py (-1888101041/10000000000) (-1887475021/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-126439723/5000000000) (126439723/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9868756879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-610516219/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2140980487/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-65383823/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-614258649/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-734354257/2500000000) := imul_px (-614258649/2000000000) (-734354257/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-133260531/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-30721241/625000000) := imul_px (-133260531/2000000000) (-30721241/625000000) hp9 hs9 (by norm_num)
  have hS9 : (842494527/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2112660641/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-958008671/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1778451267/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp115 rp116 h1 h2
  have hx10r : (22795592420631789/460000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (101600015486273751357/2048000000000000000) := imul_nn (22795592420631789/460000000000000) (101600015486273751357/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (5843819/1048576) (5900437/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (11469/2048) (28309/1048576) (by norm_num) hx10
  have hc10r : (1516608477/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7926681401/10000000000) := cos_encl2 _ (11469/2048) (isub (1516608477/2000000000) (7926681401/10000000000) (imul_nn (3876724283/5000000000) (387813761/500000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-170406181/10000000000) (170406181/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1304261903/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6100208129/10000000000) := sin_encl2 _ (11469/2048) (iadd (-1304261903/2000000000) (-6100208129/10000000000) (imul_py (-6311908961/10000000000) (-6309608683/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-104700277/5000000000) (104700277/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1516608477/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7926681401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1304261903/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-6100208129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1076312159/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (291575881/1250000000) := imul_nn (1076312159/5000000000) (291575881/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (-119940267/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-1731687059/10000000000) := imul_px (-119940267/625000000) (-1731687059/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (599023769/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4445267689/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-6709087627/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-5288589593/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp117 rp118 h1 h2
  have hx11r : (118695816003472983/2300000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (4867053595210847297097/94208000000000000000) := imul_nn (118695816003472983/2300000000000000) (4867053595210847297097/94208000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (175755/131072) (183157/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (701/512) (3701/131072) (by norm_num) hx11
  have hc11r : (862738473/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (71236241/312500000) := cos_encl2 _ (701/512) (isub (862738473/5000000000) (71236241/312500000) (imul_nn (20021191/100000000) (1001458779/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-138321077/5000000000) (138321077/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4868451063/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1970783627/2000000000) := sin_encl2 _ (701/512) (iadd (4868451063/5000000000) (1970783627/2000000000) (imul_nn (4896728643/5000000000) (391894519/400000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-1413879/250000000) (1413879/250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (862738473/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (71236241/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4868451063/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1970783627/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (464940371/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (637692539/10000000000) := imul_nn (464940371/10000000000) (637692539/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2623668141/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (110262873/400000000) := imul_nn (2623668141/10000000000) (110262873/400000000) hp11 hs11 (by norm_num)
  have hS11 : (216253701/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1270740057/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-2042709743/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-316502221/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp119 rp120 h1 h2
  have hx12r : (246005758328919237/4600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (5043662240302862111067/94208000000000000000) := imul_nn (246005758328919237/4600000000000000) (5043662240302862111067/94208000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3370149/1048576) (3431259/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3321/1024) (30555/1048576) (by norm_num) hx12
  have hc12r : (-9978007133/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982938069/2000000000) := cos_encl2 _ (3321/1024) (isub (-9978007133/10000000000) (-1982938069/2000000000) (imul_py (-4974230289/5000000000) (-99442369/100000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-5909311/2000000000) (5909311/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-651930933/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-72364467/1000000000) := sin_encl2 _ (3321/1024) (iadd (-651930933/5000000000) (-72364467/1000000000) (imul_py (-7921629/78125000) (-126692253/1250000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-144946677/5000000000) (144946677/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9978007133/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1982938069/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-651930933/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-72364467/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-166574691/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-7960707/31250000) := imul_px (-166574691/625000000) (-7960707/31250000) hp12 hc12 (by norm_num)
  have hi12 : (-348270567/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-92964649/5000000000) := imul_px (-348270567/10000000000) (-92964649/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (4967901/62500000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (633883497/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-4433690053/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1358973533/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp121 rp122 h1 h2
  have hx13r : (253929986388599301/4600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (520612644487928595717/9420800000000000000) := imul_nn (253929986388599301/4600000000000000) (520612644487928595717/9420800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5176487/1048576) (5239641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2543/512) (31577/1048576) (by norm_num) hx13
  have hc13r : (2224134161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808172793/10000000000) := cos_encl2 _ (2543/512) (isub (2224134161/10000000000) (2808172793/10000000000) (imul_nn (503116579/2000000000) (2516724059/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-145724367/5000000000) (145724367/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4876956943/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1199743423/1250000000) := sin_encl2 _ (2543/512) (iadd (-4876956943/5000000000) (-1199743423/1250000000) (imul_py (-483906241/500000000) (-193474729/200000000) pt33.2 hd13.1 (by norm_num)) (imul_px (-37894533/5000000000) (37894533/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (2224134161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (2808172793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4876956943/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1199743423/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (13674547/250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (718855697/10000000000) := imul_nn (13674547/250000000) (718855697/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2496875043/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1180212821/5000000000) := imul_px (-2496875043/10000000000) (-1180212821/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (33546151/250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (650877937/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-866320637/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-1269593177/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp123 rp124 h1 h2
  have hx14r : (3265833445397721/57500000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (669568100501395802661/11776000000000000000) := imul_nn (3265833445397721/57500000000000) (669568100501395802661/11776000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (260497/1048576) (325231/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (143/512) (32367/1048576) (by norm_num) hx14
  have hc14r : (4761410009/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9697590819/10000000000) := cos_encl2 _ (143/512) (isub (4761410009/5000000000) (9697590819/10000000000) (imul_nn (1200989463/1250000000) (9612495133/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-42547843/5000000000) (42547843/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (2458770603/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (3053512813/10000000000) := sin_encl2 _ (143/512) (iadd (2458770603/10000000000) (3053512813/10000000000) (imul_nn (2755485033/10000000000) (2756798383/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-29671443/1000000000) (29671443/1000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4761410009/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (9697590819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (2458770603/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (3053512813/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (2248932827/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (2386621691/10000000000) := imul_nn (2248932827/10000000000) (2386621691/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (145167343/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (93935443/1250000000) := imul_nn (145167343/2500000000) (93935443/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (3590778867/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (352563211/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1587473931/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1081722291/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp125 rp126 h1 h2
  have hx15r : (268096969909025829/4600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (21471019320831215421/368000000000000000) := imul_nn (268096969909025829/4600000000000000) (21471019320831215421/368000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (1816963/1048576) (1883773/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (1807/1024) (33405/1048576) (by norm_num) hx15
  have hc15r : (-559752639/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-20160217/125000000) := cos_encl2 _ (1807/1024) (isub (-559752639/2500000000) (-20160217/125000000) (imul_py (-385280547/2000000000) (-1925425181/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-312607821/10000000000) (312607821/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1218293081/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (4937032407/5000000000) := sin_encl2 _ (1807/1024) (iadd (1218293081/1250000000) (4937032407/5000000000) (imul_nn (1961543001/2000000000) (9812694457/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-61370357/10000000000) (61370357/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-559752639/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-20160217/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1218293081/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (4937032407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-10623997/200000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-366783707/10000000000) := imul_px (-10623997/200000000) (-366783707/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (110824713/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (585649511/2500000000) := imul_nn (110824713/500000000) (585649511/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (3059579017/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (5274227669/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-516675183/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-24803639/125000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp127 rp128 h1 h2
  have hx16r : (137243141750822679/2300000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1406894002179405662511/23552000000000000000) := imul_nn (137243141750822679/2300000000000000) (1406894002179405662511/23552000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (3273923/1048576) (3342141/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (6461/2048) (34109/1048576) (by norm_num) hx16
  have hc16r : (-10003421051/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989548373/10000000000) := cos_encl2 _ (6461/2048) (isub (-10003421051/10000000000) (-9989548373/10000000000) (imul_py (-4999564901/5000000000) (-4996919811/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-4291249/10000000000) (4291249/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-457181667/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (193409063/10000000000) := sin_encl2 _ (6461/2048) (iadd (-457181667/10000000000) (193409063/10000000000) (imul_py (-329803/25000000) (-32962851/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-325260467/10000000000) (325260467/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-10003421051/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9989548373/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-457181667/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (193409063/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-17916373/78125000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2193019113/10000000000) := imul_px (-17916373/78125000) (-2193019113/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-52404711/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (177357/40000000) := imul_px (-52404711/5000000000) (177357/40000000) hp16 hs16 (by norm_num)
  have hS16 : (766283273/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (770302139/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-2119105443/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-193995187/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1444316511/10000000000) (-86805527/2500000000) hM hS16 (by norm_num)
  have e2 := imul_px (-45656298623/5000000000) (-41751138071/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-35832746/9765625) (-2193019113/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (-129449645661/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (-77186665987/10000000000) := iadd (-129449645661/10000000000) (-77186665987/10000000000) (iadd (-92756913757/10000000000) (-42098360179/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16491748701/10000000000) (66384888217/10000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (879040691/10000000000) (1986661353/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (-52404711/312500000) (177357/2500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (3448914837/2500000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (33591399139/5000000000) := isub (3448914837/2500000000) (33591399139/5000000000) (isub (3626271837/2500000000) (32752923763/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (198742357/2000000000) (53749119/500000000) hM hr16 (by norm_num)
  have u2 := imul_px (-2258127497/10000000000) (477646369/5000000000) hT hi16 (by norm_num)
  have hY := iadd (-39512991/312500000) (1015137559/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-9881848557/2000000000) (-23598792629/5000000000) hT hr16 (by norm_num)
  have v2 := imul_nx (-2598003/1250000000) (49129417/10000000000) hM hi16 (by norm_num)
  have hYI := isub (-24729186101/5000000000) (-23588400617/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2563476563/10000000000) (-1203613281/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-464446867139/1000000000) (-2317129889273/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3362771739/2500000000) (20198513529/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (203260405379/2000000000) (42604560949/400000000) hw hr16 (by norm_num)
  have g2 := imul_px (-211699453/10000000000) (17911739/2000000000) hwi hi16 (by norm_num)
  have hZ := iadd (508045163721/5000000000) (53260179121/500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-144753641/312500000) (-1474924539/5000000000) hwi hr16 (by norm_num)
  have g4 := imul_nx (-10296612877/5000000000) (9735681539/2000000000) hw hi16 (by norm_num)
  have hZI := isub (-53310524207/10000000000) (4410844169/2500000000) g3 g4 (by norm_num)
  have hPR2 : (-62586323049/5000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (-14201304561/2000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4638300123/1250000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (46001938483/5000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (14201304561/2000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_neg (d := (14201304561/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (4638300123/1250000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (17/32) (35/64) (2029719/94208) (961549/4194304) (14201304561/2000000000) (4638300123/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (495/23) ≤ t) (h4 : t ≤ (2029719/94208)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (495/23) ≤ t ∧ t ≤ (2029719/94208) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp129 rp130 h1 h2
  have hx2r : (34310785437671193/2300000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (703447001090377712823/47104000000000000000) := imul_nn (34310785437671193/2300000000000000) (703447001090377712823/47104000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2465417/1048576) (2482551/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (151/64) (8567/1048576) (by norm_num) hx2
  have hc2r : (-1430221821/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3517848683/5000000000) := cos_encl2 _ (151/64) (isub (-1430221821/2000000000) (-3517848683/5000000000) (imul_py (-7093521611/10000000000) (-354664243/500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-28793747/5000000000) (28793747/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (6990352257/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1421299493/2000000000) := sin_encl2 _ (151/64) (iadd (6990352257/10000000000) (1421299493/2000000000) (imul_nn (1762076809/2500000000) (3524271243/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-57954979/10000000000) (57954979/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1430221821/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3517848683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (6990352257/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1421299493/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1223735959/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4764064869/10000000000) := imul_px (-1223735959/2500000000) (-4764064869/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1183340111/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4864407109/10000000000) := imul_nn (1183340111/2500000000) (4864407109/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1276264041/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5235935131/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1183340111/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4864407109/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp131 rp132 h1 h2
  have hx3r : (54381308289025311/2300000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2229874235944951981281/94208000000000000000) := imul_nn (54381308289025311/2300000000000000) (2229874235944951981281/94208000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2513499/524288) (2527141/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (9845/2048) (6821/524288) (by norm_num) hx3
  have hc3r : (5102411/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (53774973/500000000) := cos_encl2 _ (9845/2048) (isub (5102411/62500000) (53774973/500000000) (imul_nn (47295129/500000000) (11824783/125000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-6475841/500000000) (6475841/500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2491865637/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4971002761/5000000000) := sin_encl2 _ (9845/2048) (iadd (-2491865637/2500000000) (-4971002761/5000000000) (imul_py (-995515529/1000000000) (-497715639/500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6153629/5000000000) (6153629/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (5102411/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (53774973/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2491865637/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4971002761/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (220031377/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (589772669/10000000000) := imul_nn (220031377/5000000000) (589772669/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5465866981/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2679558213/5000000000) := imul_px (-5465866981/10000000000) (-2679558213/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2772559459/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (29128539/50000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-732506537/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-494709317/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp133 rp134 h1 h2
  have hx4r : (68621570875388421/2300000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (140689400217985423041/4710400000000000000) := imul_nn (68621570875388421/2300000000000000) (140689400217985423041/4710400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (4930835/1048576) (4965101/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (151/32) (17133/1048576) (by norm_num) hx4
  have hc4r : (-2494711/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (226999483/10000000000) := cos_encl2 _ (151/32) (isub (-2494711/250000000) (226999483/10000000000) (imul_nn (2544051/400000000) (7951221/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-32677943/2000000000) (32677943/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2500209257/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999742351/1000000000) := sin_encl2 _ (151/32) (iadd (-2500209257/2500000000) (-999742351/1000000000) (imul_py (-1249974711/1250000000) (-199969257/200000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-51967/500000000) (51967/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2494711/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (226999483/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2500209257/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-999742351/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1168877/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (106358801/10000000000) := imul_px (-1168877/250000000) (106358801/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4685812577/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1145959357/2500000000) := imul_px (-4685812577/10000000000) (-1145959357/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2749181919/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5932066601/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2709159557/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1015709349/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp135 rp136 h1 h2
  have hx5r : (159334353330883533/4600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (326670671018963546781/9420800000000000000) := imul_nn (159334353330883533/4600000000000000) (326670671018963546781/9420800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3378401/1048576) (3417887/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6637/2048) (19743/1048576) (by norm_num) hx5
  have hc5r : (-2492385117/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9930508563/10000000000) := cos_encl2 _ (6637/2048) (isub (-2492385117/2500000000) (-9930508563/10000000000) (imul_py (-2487726609/2500000000) (-1989828519/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1164627/625000000) (1164627/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-73564803/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-401071143/5000000000) := sin_encl2 _ (6637/2048) (iadd (-73564803/625000000) (-401071143/5000000000) (imul_py (-6185483/62500000) (-494750927/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-11709973/625000000) (11709973/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2492385117/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9930508563/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-73564803/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-401071143/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4134529187/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-401606449/1000000000) := imul_px (-4134529187/10000000000) (-401606449/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-488136161/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-40549977/1250000000) := imul_px (-488136161/10000000000) (-40549977/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (1363834651/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1916002111/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-236258211/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5402946561/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp137 rp138 h1 h2
  have hx6r : (177384187453484979/4600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (727353647624781003291/18841600000000000000) := imul_nn (177384187453484979/4600000000000000) (727353647624781003291/18841600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (113071/131072) (118609/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (905/1024) (2769/131072) (by norm_num) hx6
  have hc6r : (386094573/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6505595551/10000000000) := cos_encl2 _ (905/1024) (isub (386094573/625000000) (6505595551/10000000000) (imul_nn (3170423361/5000000000) (6342261997/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-81666777/5000000000) (81666777/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1519152973/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (983182597/1250000000) := sin_encl2 _ (905/1024) (iadd (1519152973/2000000000) (983182597/1250000000) (imul_nn (3864875091/5000000000) (7731475459/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-133985317/10000000000) (133985317/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (386094573/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6505595551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1519152973/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (983182597/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (563694041/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2441944303/10000000000) := imul_nn (563694041/2500000000) (2441944303/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (2772434327/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (147619207/500000000) := imul_nn (2772434327/10000000000) (147619207/500000000) hp6 hs6 (by norm_num)
  have hS6 : (723722163/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2178973207/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-783505237/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2450562421/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp139 rp140 h1 h2
  have hx7r : (192645104756383521/4600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (987412700458052331669/23552000000000000000) := imul_nn (192645104756383521/4600000000000000) (987412700458052331669/23552000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2191657/524288) (2215639/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (269/64) (11991/524288) (by norm_num) hx7
  have hc7r : (-20300141/40000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1168596199/2500000000) := cos_encl2 _ (269/64) (isub (-20300141/40000000) (-1168596199/2500000000) (imul_py (-4875347577/10000000000) (-4874072469/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-199687673/10000000000) (199687673/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-8842539953/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8617248101/10000000000) := sin_encl2 _ (269/64) (iadd (-8842539953/10000000000) (-8617248101/10000000000) (imul_py (-8731035793/10000000000) (-8728752261/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-696901/62500000) (696901/62500000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-20300141/40000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1168596199/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-8842539953/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-8617248101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-109435013/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1564431837/10000000000) := imul_px (-109435013/625000000) (-1564431837/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1525401779/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-360504587/1250000000) := imul_px (-1525401779/5000000000) (-360504587/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (1867650607/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2793514577/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-3092412253/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5334599117/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp141 rp142 h1 h2
  have hx8r : (205864712626211199/4600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (4220682006538663525713/94208000000000000000) := imul_nn (205864712626211199/4600000000000000) (4220682006538663525713/94208000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (808343/1048576) (859753/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1629/2048) (25705/1048576) (by norm_num) hx8
  have hc8r : (6822747491/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7174987453/10000000000) := cos_encl2 _ (1629/2048) (isub (6822747491/10000000000) (7174987453/10000000000) (imul_nn (1749453957/2500000000) (1749979779/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-175068337/10000000000) (175068337/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3483882237/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7313105117/10000000000) := sin_encl2 _ (1629/2048) (iadd (3483882237/5000000000) (7313105117/10000000000) (imul_nn (178484047/250000000) (7141507711/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-85798703/5000000000) (85798703/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (6822747491/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7174987453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3483882237/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7313105117/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2118219677/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (71910781/312500000) := imul_nn (2118219677/10000000000) (71910781/312500000) hp8 hc8 (by norm_num)
  have hi8 : (2163242277/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1172720881/5000000000) := imul_nn (2163242277/10000000000) (1172720881/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (996467571/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5094659569/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4021582229/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-597831471/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp143 rp144 h1 h2
  have hx9r : (54381308289048279/1150000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (4459748471888103601809/94208000000000000000) := imul_nn (54381308289048279/1150000000000000) (4459748471888103601809/94208000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1733187/524288) (1760189/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (6823/2048) (13501/524288) (by norm_num) hx9
  have hc9r : (-9868756879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-610516219/625000000) := cos_encl2 _ (6823/2048) (isub (-9868756879/10000000000) (-610516219/625000000) (imul_py (-4910068087/5000000000) (-9816880209/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-9724141/2000000000) (9724141/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2140980487/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-65383823/400000000) := sin_encl2 _ (6823/2048) (iadd (-2140980487/10000000000) (-65383823/400000000) (imul_py (-1888101041/10000000000) (-1887475021/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-126439723/5000000000) (126439723/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9868756879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-610516219/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2140980487/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-65383823/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1483820287/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2838281853/10000000000) := imul_px (-1483820287/5000000000) (-2838281853/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-128763139/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-474950829/10000000000) := imul_px (-128763139/2000000000) (-474950829/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (101822971/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (564094429/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1166349481/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-433013523/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp145 rp146 h1 h2
  have hx10r : (22795592420631789/460000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (101600015486273751357/2048000000000000000) := imul_nn (22795592420631789/460000000000000) (101600015486273751357/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (5843819/1048576) (5900437/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (11469/2048) (28309/1048576) (by norm_num) hx10
  have hc10r : (1516608477/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7926681401/10000000000) := cos_encl2 _ (11469/2048) (isub (1516608477/2000000000) (7926681401/10000000000) (imul_nn (3876724283/5000000000) (387813761/500000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-170406181/10000000000) (170406181/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1304261903/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6100208129/10000000000) := sin_encl2 _ (11469/2048) (iadd (-1304261903/2000000000) (-6100208129/10000000000) (imul_py (-6311908961/10000000000) (-6309608683/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-104700277/5000000000) (104700277/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1516608477/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7926681401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1304261903/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-6100208129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2076553963/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2250176671/10000000000) := imul_nn (2076553963/10000000000) (2250176671/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-925614251/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-417622991/2500000000) := imul_px (-925614251/5000000000) (-417622991/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (3094783673/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4506554387/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3258313213/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1283650037/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp147 rp148 h1 h2
  have hx11r : (118695816003472983/2300000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (4867053595210847297097/94208000000000000000) := imul_nn (118695816003472983/2300000000000000) (4867053595210847297097/94208000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (175755/131072) (183157/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (701/512) (3701/131072) (by norm_num) hx11
  have hc11r : (862738473/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (71236241/312500000) := cos_encl2 _ (701/512) (isub (862738473/5000000000) (71236241/312500000) (imul_nn (20021191/100000000) (1001458779/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-138321077/5000000000) (138321077/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4868451063/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1970783627/2000000000) := sin_encl2 _ (701/512) (iadd (4868451063/5000000000) (1970783627/2000000000) (imul_nn (4896728643/5000000000) (391894519/400000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-1413879/250000000) (1413879/250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (862738473/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (71236241/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4868451063/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1970783627/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (447842767/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (614242059/10000000000) := imul_nn (447842767/10000000000) (614242059/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (252718601/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1327600881/5000000000) := imul_nn (252718601/1000000000) (1327600881/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (88565661/250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2560398223/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-124670013/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1239699193/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp149 rp150 h1 h2
  have hx12r : (246005758328919237/4600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (5043662240302862111067/94208000000000000000) := imul_nn (246005758328919237/4600000000000000) (5043662240302862111067/94208000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3370149/1048576) (3431259/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3321/1024) (30555/1048576) (by norm_num) hx12
  have hc12r : (-9978007133/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982938069/2000000000) := cos_encl2 _ (3321/1024) (isub (-9978007133/10000000000) (-1982938069/2000000000) (imul_py (-4974230289/5000000000) (-99442369/100000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-5909311/2000000000) (5909311/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-651930933/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-72364467/1000000000) := sin_encl2 _ (3321/1024) (iadd (-651930933/5000000000) (-72364467/1000000000) (imul_py (-7921629/78125000) (-126692253/1250000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-144946677/5000000000) (144946677/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9978007133/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1982938069/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-651930933/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-72364467/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2563697483/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-76575437/312500000) := imul_px (-2563697483/10000000000) (-76575437/312500000) hp12 hc12 (by norm_num)
  have hi12 : (-83751879/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-178848653/10000000000) := imul_px (-83751879/2500000000) (-178848653/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (978928957/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1335191231/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-1081111983/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-2658247039/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp151 rp152 h1 h2
  have hx13r : (253929986388599301/4600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (520612644487928595717/9420800000000000000) := imul_nn (253929986388599301/4600000000000000) (520612644487928595717/9420800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5176487/1048576) (5239641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2543/512) (31577/1048576) (by norm_num) hx13
  have hc13r : (2224134161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808172793/10000000000) := cos_encl2 _ (2543/512) (isub (2224134161/10000000000) (2808172793/10000000000) (imul_nn (503116579/2000000000) (2516724059/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-145724367/5000000000) (145724367/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4876956943/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1199743423/1250000000) := sin_encl2 _ (2543/512) (iadd (-4876956943/5000000000) (-1199743423/1250000000) (imul_py (-483906241/500000000) (-193474729/200000000) pt33.2 hd13.1 (by norm_num)) (imul_px (-37894533/5000000000) (37894533/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (2224134161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (2808172793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4876956943/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1199743423/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (105098763/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (690615487/10000000000) := imul_nn (105098763/2000000000) (690615487/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2398785431/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2267696831/10000000000) := imul_px (-2398785431/10000000000) (-2267696831/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (376105693/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (3360997949/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-6723233363/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-492594387/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp153 rp154 h1 h2
  have hx14r : (3265833445397721/57500000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (669568100501395802661/11776000000000000000) := imul_nn (3265833445397721/57500000000000) (669568100501395802661/11776000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (260497/1048576) (325231/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (143/512) (32367/1048576) (by norm_num) hx14
  have hc14r : (4761410009/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9697590819/10000000000) := cos_encl2 _ (143/512) (isub (4761410009/5000000000) (9697590819/10000000000) (imul_nn (1200989463/1250000000) (9612495133/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-42547843/5000000000) (42547843/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (2458770603/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (3053512813/10000000000) := sin_encl2 _ (143/512) (iadd (2458770603/10000000000) (3053512813/10000000000) (imul_nn (2755485033/10000000000) (2756798383/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-29671443/1000000000) (29671443/1000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4761410009/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (9697590819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (2458770603/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (3053512813/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (431616757/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (286276253/1250000000) := imul_nn (431616757/2000000000) (286276253/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (111442471/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (2253519/31250000) := imul_nn (111442471/2000000000) (2253519/31250000) hp14 hs14 (by norm_num)
  have hS14 : (3662506557/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (5651207973/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-385376313/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-420481779/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp155 rp156 h1 h2
  have hx15r : (268096969909025829/4600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (21471019320831215421/368000000000000000) := imul_nn (268096969909025829/4600000000000000) (21471019320831215421/368000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (1816963/1048576) (1883773/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (1807/1024) (33405/1048576) (by norm_num) hx15
  have hc15r : (-559752639/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-20160217/125000000) := cos_encl2 _ (1807/1024) (isub (-559752639/2500000000) (-20160217/125000000) (imul_py (-385280547/2000000000) (-1925425181/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-312607821/10000000000) (312607821/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1218293081/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (4937032407/5000000000) := sin_encl2 _ (1807/1024) (iadd (1218293081/1250000000) (4937032407/5000000000) (imul_nn (1961543001/2000000000) (9812694457/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-61370357/10000000000) (61370357/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-559752639/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-20160217/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1218293081/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (4937032407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-509191983/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-351587639/10000000000) := imul_px (-509191983/10000000000) (-351587639/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (2124663579/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2245543069/10000000000) := imul_nn (2124663579/10000000000) (2245543069/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1576657287/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2649810167/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-4041357429/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-1959274721/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp157 rp158 h1 h2
  have hx16r : (137243141750822679/2300000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1406894002179405662511/23552000000000000000) := imul_nn (137243141750822679/2300000000000000) (1406894002179405662511/23552000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (3273923/1048576) (3342141/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (6461/2048) (34109/1048576) (by norm_num) hx16
  have hc16r : (-10003421051/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989548373/10000000000) := cos_encl2 _ (6461/2048) (isub (-10003421051/10000000000) (-9989548373/10000000000) (imul_py (-4999564901/5000000000) (-4996919811/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-4291249/10000000000) (4291249/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-457181667/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (193409063/10000000000) := sin_encl2 _ (6461/2048) (iadd (-457181667/10000000000) (193409063/10000000000) (imul_py (-329803/25000000) (-32962851/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-325260467/10000000000) (325260467/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-10003421051/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9989548373/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-457181667/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (193409063/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-2196067583/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-420008509/2000000000) := imul_px (-2196067583/10000000000) (-420008509/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (-100365849/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (10614853/2500000000) := imul_px (-100365849/10000000000) (10614853/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (957246991/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3199577789/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-2070861639/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-1916815309/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-724904343/5000000000) (-209397779/5000000000) hM hS16 (by norm_num)
  have e2 := imul_px (-89233763907/10000000000) (-41253199041/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-2196067583/625000000) (-420008509/125000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (-125820653921/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (-75272675319/10000000000) := iadd (-125820653921/10000000000) (-75272675319/10000000000) (iadd (-90683572593/10000000000) (-41671994599/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20601620023/10000000000) (68935162941/10000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (838606697/10000000000) (1876718361/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (-100365849/625000000) (10614853/156250000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (1804555107/1000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (17425602457/2500000000) := isub (1804555107/1000000000) (17425602457/2500000000) (isub (9362450831/5000000000) (17024139061/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (918768613/10000000000) (248773281/2500000000) hM hr16 (by norm_num)
  have u2 := imul_px (-2162390357/10000000000) (36591659/400000000) hT hi16 (by norm_num)
  have hY := iadd (-77726359/625000000) (1909884599/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-47314454171/10000000000) (-5649570977/1250000000) hT hr16 (by norm_num)
  have v2 := imul_nx (-9619711/5000000000) (11369569/2500000000) hM hi16 (by norm_num)
  have hYI := isub (-47359932447/10000000000) (-22588664197/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-261/1024) (-245/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-580556752869/1250000000) (-4634245130109/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10088315217/5000000000) (6732837843/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (486605596859/5000000000) (509976746027/5000000000) hw hr16 (by norm_num)
  have g2 := imul_px (-54059759/2000000000) (22869787/2000000000) hwi hi16 (by norm_num)
  have hZ := iadd (972940894923/10000000000) (1020067840989/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1478576693/2500000000) (-529647279/1250000000) hwi hr16 (by norm_num)
  have g4 := imul_nx (-616252459/312500000) (11653614279/2500000000) hw hi16 (by norm_num)
  have hZI := isub (-3283047743/625000000) (1935362557/1250000000) g3 g4 (by norm_num)
  have hPR2 : (-121708195727/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (-17334502777/2500000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8072125591/2000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (93463016159/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (17334502777/2500000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_neg (d := (17334502777/2500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (8072125591/2000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (35/64) (9/16) (2029719/94208) (1841565/8388608) (17334502777/2500000000) (8072125591/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (2029719/94208) ≤ t) (h4 : t ≤ (1015959/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2029719/94208) ≤ t ∧ t ≤ (1015959/47104) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp159 rp160 h1 h2
  have hx2r : (703447001088530668533/47104000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (352104558207702174903/23552000000000000000) := imul_nn (703447001088530668533/47104000000000000000) (352104558207702174903/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (620561/262144) (624879/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (4865/2048) (2159/262144) (by norm_num) hx2
  have hc2r : (-7263273441/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3574412069/5000000000) := cos_encl2 _ (4865/2048) (isub (-7263273441/10000000000) (-3574412069/5000000000) (imul_py (-720617099/1000000000) (-7205926589/10000000000) pt83.1 hd2.1 (by norm_num)) (imul_px (-57102451/10000000000) (57102451/10000000000) pt83.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (859218479/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6992682039/10000000000) := sin_encl2 _ (4865/2048) (iadd (859218479/1250000000) (6992682039/10000000000) (imul_nn (3466548681/5000000000) (6933332509/10000000000) pt83.2 hd2.1 (by norm_num)) (imul_nx (-5934953/1000000000) (5934953/1000000000) pt83.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7263273441/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3574412069/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (859218479/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6992682039/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-201034361/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4840666129/10000000000) := imul_px (-201034361/400000000) (-4840666129/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (465440437/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4838621927/10000000000) := imul_nn (465440437/1000000000) (4838621927/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (198965639/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5159333871/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (465440437/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4838621927/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp161 rp162 h1 h2
  have hx3r : (1114937117970627931491/47104000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1116145042183867555041/47104000000000000000) := imul_nn (1114937117970627931491/47104000000000000000) (1116145042183867555041/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5054275/1048576) (5081277/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4949/1024) (13501/1048576) (by norm_num) hx3
  have hc3r : (1075345843/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1331085741/10000000000) := cos_encl2 _ (4949/1024) (isub (1075345843/10000000000) (1331085741/10000000000) (imul_nn (601582961/5000000000) (601632831/5000000000) pt84.1 hd3.1 (by norm_num)) (imul_nx (-127820079/10000000000) (127820079/10000000000) pt84.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9942836357/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4955514023/5000000000) := sin_encl2 _ (4949/1024) (iadd (-9942836357/10000000000) (-4955514023/5000000000) (imul_py (-9927343641/10000000000) (-4963260381/5000000000) pt84.2 hd3.1 (by norm_num)) (imul_px (-3873179/2500000000) (3873179/2500000000) pt84.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1075345843/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1331085741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9942836357/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4955514023/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (289826009/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (371283367/5000000000) := imul_nn (289826009/5000000000) (371283367/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1386691197/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-5342418397/10000000000) := imul_px (-1386691197/2500000000) (-5342418397/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (5553792993/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1180380121/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-446180209/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-50379647/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp163 rp164 h1 h2
  have hx4r : (1406894002178005156401/47104000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (70420911641495326401/2355200000000000000) := imul_nn (1406894002178005156401/47104000000000000000) (70420911641495326401/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (4965091/1048576) (4999453/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9731/2048) (17181/1048576) (by norm_num) hx4
  have hc4r : (4537621/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (277192453/5000000000) := cos_encl2 _ (9731/2048) (isub (4537621/200000000) (277192453/5000000000) (imul_nn (390606757/10000000000) (390659199/10000000000) pt85.1 hd4.1 (by norm_num)) (imul_nx (-163725707/10000000000) (163725707/10000000000) pt85.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4999383669/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9984624043/10000000000) := sin_encl2 _ (9731/2048) (iadd (-4999383669/5000000000) (-9984624043/10000000000) (imul_py (-2498091589/2500000000) (-399641001/400000000) pt85.2 hd4.1 (by norm_num)) (imul_px (-3200491/5000000000) (3200491/5000000000) pt85.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4537621/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (277192453/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4999383669/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9984624043/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (52012693/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (66360121/2500000000) := imul_nn (52012693/5000000000) (66360121/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-4787427669/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-286123053/625000000) := imul_px (-4787427669/10000000000) (-286123053/625000000) hp4 hs4 (by norm_num)
  have hS4 : (5657818379/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6167341089/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5679788087/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2540882659/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp165 rp166 h1 h2
  have hx5r : (3266706710185935290073/94208000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (163512293207954000541/4710400000000000000) := imul_nn (3266706710185935290073/94208000000000000000) (163512293207954000541/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3417857/1048576) (3457279/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3357/1024) (19711/1048576) (by norm_num) hx5
  have hc5r : (-9932295153/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4939650531/5000000000) := cos_encl2 _ (3357/1024) (isub (-9932295153/10000000000) (-4939650531/5000000000) (imul_py (-619167079/625000000) (-9904922951/10000000000) pt86.1 hd5.1 (by norm_num)) (imul_nx (-25621889/10000000000) (25621889/10000000000) pt86.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-154924489/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294138817/2500000000) := sin_encl2 _ (3357/1024) (iadd (-154924489/1000000000) (-294138817/2500000000) (imul_py (-1363020489/10000000000) (-1362779669/10000000000) pt86.2 hd5.1 (by norm_num)) (imul_nx (-186224401/10000000000) (186224401/10000000000) pt86.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9932295153/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4939650531/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-154924489/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-294138817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2111990389/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3995355317/10000000000) := imul_px (-2111990389/5000000000) (-3995355317/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-329429429/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-95163743/2000000000) := imul_px (-329429429/5000000000) (-95163743/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (1433837601/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (542996443/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1267729389/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5557584033/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp167 rp168 h1 h2
  have hx6r : (3636768238120202808999/94208000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (364070831719673946651/9420800000000000000) := imul_nn (3636768238120202808999/94208000000000000000) (364070831719673946651/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (948189/1048576) (992291/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1895/2048) (22051/1048576) (by norm_num) hx6
  have hc6r : (1169338579/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3091994381/5000000000) := cos_encl2 _ (1895/2048) (isub (1169338579/2000000000) (3091994381/5000000000) (imul_nn (60146757/100000000) (6016005957/10000000000) pt87.1 hd6.1 (by norm_num)) (imul_px (-33596561/2000000000) (33596561/2000000000) pt87.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (31438763/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2028620977/2500000000) := sin_encl2 _ (1895/2048) (iadd (31438763/40000000) (2028620977/2500000000) (imul_nn (7986204181/10000000000) (7987970477/10000000000) pt87.2 hd6.1 (by norm_num)) (imul_px (-126513431/10000000000) (126513431/10000000000) pt87.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1169338579/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3091994381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (31438763/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2028620977/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (533506907/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1193564867/5000000000) := imul_nn (533506907/2500000000) (1193564867/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (573753317/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1566167611/5000000000) := imul_nn (573753317/2000000000) (1566167611/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (3567865229/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2279557753/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-86747009/250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2425248811/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp169 rp170 h1 h2
  have hx7r : (3949650801828505089501/94208000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (494241232281247989909/11776000000000000000) := imul_nn (3949650801828505089501/94208000000000000000) (494241232281247989909/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2215471/524288) (2239441/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (8701/2048) (11985/524288) (by norm_num) hx7
  have hc7r : (-4678421459/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1067092547/2500000000) := cos_encl2 _ (8701/2048) (isub (-4678421459/10000000000) (-1067092547/2500000000) (imul_py (-894796061/2000000000) (-2236405671/5000000000) pt88.1 hd7.1 (by norm_num)) (imul_nx (-102220577/5000000000) (102220577/5000000000) pt88.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-452281139/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1104842437/1250000000) := sin_encl2 _ (8701/2048) (iadd (-452281139/500000000) (-1104842437/1250000000) (imul_py (-4471674749/5000000000) (-4470506389/5000000000) pt88.2 hd7.1 (by norm_num)) (imul_nx (-51136641/5000000000) (51136641/5000000000) pt88.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4678421459/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1067092547/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-452281139/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1104842437/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-166395341/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-142854611/1000000000) := imul_px (-166395341/1000000000) (-142854611/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3217216533/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-59163317/200000000) := imul_px (-3217216533/10000000000) (-59163317/200000000) hp7 hs7 (by norm_num)
  have hS7 : (1903911819/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (782642349/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6687096893/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5383414661/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp171 rp172 h1 h2
  have hx8r : (4220682006534957258819/94208000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2112627349244409722193/47104000000000000000) := imul_nn (4220682006534957258819/94208000000000000000) (2112627349244409722193/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (859239/1048576) (910233/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (27/32) (25497/1048576) (by norm_num) hx8
  have hc8r : (6463018791/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6828330809/10000000000) := cos_encl2 _ (27/32) (isub (6463018791/10000000000) (6828330809/10000000000) (imul_nn (1661173081/2500000000) (1661664319/2500000000) pt89.1 hd8.1 (by norm_num)) (imul_px (-181673533/10000000000) (181673533/10000000000) pt89.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (7307580851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (954128457/1250000000) := sin_encl2 _ (27/32) (iadd (7307580851/10000000000) (954128457/1250000000) (imul_nn (7469199867/10000000000) (2918519/3906250) pt89.2 hd8.1 (by norm_num)) (imul_px (-20202377/1250000000) (20202377/1250000000) pt89.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (6463018791/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (6828330809/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (7307580851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (954128457/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (8026147/40000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (565572407/2500000000) := imul_nn (8026147/40000000) (565572407/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (1134371569/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (316111649/1250000000) := imul_nn (1134371569/5000000000) (316111649/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (3910448569/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (337053689/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-883670751/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2854521469/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp173 rp174 h1 h2
  have hx9r : (1114937117971098826299/23552000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2232290084366833954449/47104000000000000000) := imul_nn (1114937117971098826299/23552000000000000000) (2232290084366833954449/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3520153/1048576) (3574119/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (433/128) (26983/1048576) (by norm_num) hx9
  have hc9r : (-488597289/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-602861561/625000000) := cos_encl2 _ (433/128) (isub (-488597289/500000000) (-602861561/625000000) (imul_py (-2427618229/2500000000) (-121340723/125000000) pt90.1 hd9.1 (by norm_num)) (imul_nx (-1921027/312500000) (1921027/312500000) pt90.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-659688217/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-53455071/250000000) := sin_encl2 _ (433/128) (iadd (-659688217/2500000000) (-53455071/250000000) (imul_py (-95554933/400000000) (-2388082383/10000000000) pt90.2 hd9.1 (by norm_num)) (imul_nx (-249879543/10000000000) (249879543/10000000000) pt90.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-488597289/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-602861561/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-659688217/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-53455071/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-380145537/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2802695449/10000000000) := imul_px (-380145537/1250000000) (-2802695449/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-164243257/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-3106399/50000000) := imul_px (-164243257/2000000000) (-3106399/50000000) hp9 hs9 (by norm_num)
  have hS9 : (869284273/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (103606543/400000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-130989251/250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3475801269/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp175 rp176 h1 h2
  have hx10r : (467360071236488223609/9420800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (50855044532479222077/1024000000000000000) := imul_nn (467360071236488223609/9420800000000000000) (50855044532479222077/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2950051/524288) (2978397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (11579/2048) (14173/524288) (by norm_num) hx10
  have hc10r : (61889573/78125000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8243072029/10000000000) := cos_encl2 _ (11579/2048) (isub (61889573/78125000) (8243072029/10000000000) (imul_nn (8080991799/10000000000) (4041972787/5000000000) pt91.1 hd10.1 (by norm_num)) (imul_nx (-31825291/2000000000) (31825291/2000000000) pt91.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1220988443/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5665727181/10000000000) := sin_encl2 _ (11579/2048) (iadd (-1220988443/2000000000) (-5665727181/10000000000) (imul_py (-5886410109/10000000000) (-5884259287/10000000000) pt91.2 hd10.1 (by norm_num)) (imul_px (-109266053/5000000000) (109266053/5000000000) pt91.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (61889573/78125000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8243072029/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1220988443/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-5665727181/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2169337851/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2425712217/10000000000) := imul_nn (2169337851/10000000000) (2425712217/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-449129671/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-1551512919/10000000000) := imul_px (-449129671/2500000000) (-1551512919/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (759655531/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (313492237/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-1759022181/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-1256828547/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp177 rp178 h1 h2
  have hx11r : (2433526797603567470523/47104000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2436163283457866438217/47104000000000000000) := imul_nn (2433526797603567470523/47104000000000000000) (2436163283457866438217/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (732555/524288) (761973/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (2919/2048) (14709/524288) (by norm_num) hx11
  have hc11r : (292936733/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (345498441/2000000000) := cos_encl2 _ (2919/2048) (isub (292936733/2500000000) (345498441/2000000000) (imul_nn (289866853/2000000000) (181238109/1250000000) pt92.1 hd11.1 (by norm_num)) (imul_px (-277587333/10000000000) (277587333/10000000000) pt92.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (615609953/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (198700157/200000000) := sin_encl2 _ (2919/2048) (iadd (615609953/625000000) (198700157/200000000) (imul_nn (9890436607/10000000000) (9894330491/10000000000) pt92.2 hd11.1 (by norm_num)) (imul_px (-40677359/10000000000) (40677359/10000000000) pt92.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (292936733/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (345498441/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (615609953/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (198700157/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (152061837/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (96651023/2000000000) := imul_nn (152061837/5000000000) (96651023/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (639119441/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (694814041/2500000000) := imul_nn (639119441/2500000000) (694814041/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1671372899/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5499130907/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-55995137/125000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-281007253/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp179 rp180 h1 h2
  have hx12r : (5043662240299147725297/94208000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2524563275012873943387/47104000000000000000) := imul_nn (5043662240299147725297/94208000000000000000) (2524563275012873943387/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3430969/1048576) (3492295/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6761/2048) (30663/1048576) (by norm_num) hx12
  have hc12r : (-9919282479/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9822070511/10000000000) := cos_encl2 _ (6761/2048) (isub (-9919282479/10000000000) (-9822070511/10000000000) (imul_py (-1234098389/1250000000) (-4934282939/5000000000) pt93.1 hd12.1 (by norm_num)) (imul_nx (-46495367/10000000000) (46495367/10000000000) pt93.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1878697163/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1300607079/10000000000) := sin_encl2 _ (6761/2048) (iadd (-1878697163/10000000000) (-1300607079/10000000000) (imul_py (-49687251/312500000) (-158931221/1000000000) pt93.2 hd12.1 (by norm_num)) (imul_nx (-288705131/10000000000) (288705131/10000000000) pt93.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9919282479/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9822070511/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1878697163/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1300607079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-662377323/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-37930047/156250000) := imul_px (-662377323/2500000000) (-37930047/156250000) hp12 hc12 (by norm_num)
  have hi12 : (-50181307/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-80361203/2500000000) := imul_px (-50181307/1000000000) (-80361203/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (346618253/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3071607899/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-498142403/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-642375709/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp181 rp182 h1 h2
  have hx13r : (5206126444875569541681/94208000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (260588338425817292037/4710400000000000000) := imul_nn (5206126444875569541681/94208000000000000000) (260588338425817292037/4710400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5238993/1048576) (5302063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (5147/1024) (31535/1048576) (by norm_num) hx13
  have hc13r : (350126569/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3374486623/10000000000) := cos_encl2 _ (5147/1024) (isub (350126569/1250000000) (3374486623/10000000000) (imul_nn (192940703/625000000) (3088447927/10000000000) pt94.1 hd13.1 (by norm_num)) (imul_nx (-35754837/1250000000) (35754837/1250000000) pt94.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9604006861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9413940973/10000000000) := sin_encl2 _ (5147/1024) (iadd (-9604006861/10000000000) (-9413940973/10000000000) (imul_py (-2377781127/2500000000) (-4753411663/5000000000) pt94.2 hd13.1 (by norm_num)) (imul_px (-92882353/10000000000) (92882353/10000000000) pt94.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (350126569/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3374486623/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9604006861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9413940973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (661792259/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (863824669/10000000000) := imul_nn (661792259/10000000000) (863824669/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-491700159/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-278027729/1250000000) := imul_px (-491700159/2000000000) (-278027729/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (271005753/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (491929071/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-297596993/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-1198431167/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp183 rp184 h1 h2
  have hx14r : (66956810050093099701/1177600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (335146755692437021221/5888000000000000000) := imul_nn (66956810050093099701/1177600000000000000) (335146755692437021221/5888000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (325049/1048576) (389703/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (349/1024) (32327/1048576) (by norm_num) hx14
  have hc14r : (931727837/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9527858403/10000000000) := cos_encl2 _ (349/1024) (isub (931727837/1000000000) (9527858403/10000000000) (imul_nn (376813157/400000000) (1178100981/1250000000) pt95.1 hd14.1 (by norm_num)) (imul_px (-20610111/2000000000) (20610111/2000000000) pt95.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (1525226693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (227072799/625000000) := sin_encl2 _ (349/1024) (iadd (1525226693/5000000000) (227072799/625000000) (imul_nn (3341014837/10000000000) (3342603333/10000000000) pt95.2 hd14.1 (by norm_num)) (imul_px (-290561451/10000000000) (290561451/10000000000) pt95.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (931727837/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (9527858403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (1525226693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (227072799/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (422300691/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (2344849763/10000000000) := imul_nn (422300691/2000000000) (2344849763/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (691300893/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (894138559/10000000000) := imul_nn (691300893/10000000000) (894138559/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (173326611/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (6280282331/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1687155983/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-3899586109/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp185 rp186 h1 h2
  have hx15r : (5496580946129070672849/94208000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (10747140524462923581/184000000000000000) := imul_nn (5496580946129070672849/94208000000000000000) (10747140524462923581/184000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (1883753/1048576) (1950103/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (117/64) (33175/1048576) (by norm_num) hx15
  have hc15r : (-2850944993/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-559435791/2500000000) := cos_encl2 _ (117/64) (isub (-2850944993/10000000000) (-559435791/2500000000) (imul_py (-2544980943/10000000000) (-1271853607/5000000000) pt96.1 hd15.1 (by norm_num)) (imul_px (-6119281/200000000) (6119281/200000000) pt96.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (9360717/9765625) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9751251233/10000000000) := sin_encl2 _ (117/64) (iadd (9360717/9765625) (9751251233/10000000000) (imul_nn (4832946343/5000000000) (1934146551/2000000000) pt96.2 hd15.1 (by norm_num)) (imul_nx (-40259239/5000000000) (40259239/5000000000) pt96.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-2850944993/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-559435791/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (9360717/9765625) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (9751251233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-676379819/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-30488683/625000000) := imul_px (-676379819/10000000000) (-30488683/625000000) hp15 hc15 (by norm_num)
  have hi15 : (522393169/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (1156730409/5000000000) := imul_nn (522393169/2500000000) (1156730409/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2790152401/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (5792463403/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-582381407/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-1586125291/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp187 rp188 h1 h2
  have hx16r : (2813788004356950072699/47104000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (704209116414728737071/11776000000000000000) := imul_nn (2813788004356950072699/47104000000000000000) (704209116414728737071/11776000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (1670783/524288) (1704833/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (6593/2048) (17025/524288) (by norm_num) hx16
  have hc16r : (-9995059161/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-496971311/500000000) := cos_encl2 _ (6593/2048) (isub (-9995059161/10000000000) (-496971311/500000000) (imul_py (-398794837/400000000) (-1245576807/1250000000) pt97.1 hd16.1 (by norm_num)) (imul_nx (-6297059/2500000000) (6297059/2500000000) pt97.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-1099424059/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-225759811/5000000000) := sin_encl2 _ (6593/2048) (iadd (-1099424059/10000000000) (-225759811/5000000000) (imul_py (-775676323/10000000000) (-387633679/5000000000) pt97.2 hd16.1 (by norm_num)) (imul_nx (-40468467/1250000000) (40468467/1250000000) pt97.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-9995059161/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-496971311/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-1099424059/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-225759811/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-2291378771/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2089505667/10000000000) := imul_px (-2291378771/10000000000) (-2089505667/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-126022113/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-11865031/1250000000) := imul_px (-126022113/5000000000) (-11865031/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (49877363/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (462869717/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-2455547741/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-1681045539/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp189 rp190 h1 h2
  have hx17r : (1437656738870632686861/23552000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (2878428595814918434449/47104000000000000000) := imul_nn (1437656738870632686861/23552000000000000000) (2878428595814918434449/47104000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 9 (4711395/1048576) (4781085/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4635/1024) (34845/1048576) (by norm_num) hx17
  have hc17r : (-435216543/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95119499/625000000) := cos_encl2 _ (4635/1024) (isub (-435216543/2000000000) (-95119499/625000000) (imul_py (-924753973/5000000000) (-1848486753/10000000000) pt98.1 hd17.1 (by norm_num)) (imul_nx (-326574769/10000000000) (326574769/10000000000) pt98.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (-4944469209/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9760591059/10000000000) := sin_encl2 _ (4635/1024) (iadd (-4944469209/5000000000) (-9760591059/10000000000) (imul_py (-9827477823/10000000000) (-4911025827/5000000000) pt98.2 hd17.1 (by norm_num)) (imul_nx (-12292119/2000000000) (12292119/2000000000) pt98.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-435216543/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-95119499/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (-4944469209/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9760591059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-241529231/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1932599/62500000) := imul_px (-241529231/5000000000) (-1932599/62500000) hp17 hc17 (by norm_num)
  have hi17 : (-2195199359/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-61972403/312500000) := imul_px (-2195199359/10000000000) (-61972403/312500000) hp17 hs17 (by norm_num)
  have hS17 : (491099/312500000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (424217737/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (-7106294841/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (-732832487/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp192 rp193 h1 h2
  have hx18r : (733330309257917020257/11776000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (146824960039066959027/2355200000000000000) := imul_nn (733330309257917020257/11776000000000000000) (146824960039066959027/2355200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 9 (6002569/1048576) (6073463/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (11793/2048) (35447/1048576) (by norm_num) hx18
  have hc18r : (105993409/125000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (8823218873/10000000000) := cos_encl2 _ (11793/2048) (isub (105993409/125000000) (8823218873/10000000000) (imul_nn (8648873463/10000000000) (865381813/1000000000) pt191.1 hd18.1 (by norm_num)) (imul_nx (-169400743/10000000000) (169400743/10000000000) pt191.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (-530367219/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4715726099/10000000000) := sin_encl2 _ (11793/2048) (iadd (-530367219/1000000000) (-4715726099/10000000000) (imul_py (-5011130789/10000000000) (-2003307/4000000) pt191.2 hd18.1 (by norm_num)) (imul_px (-292541401/10000000000) (292541401/10000000000) pt191.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (105993409/125000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (8823218873/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (-530367219/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4715726099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (834156947/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (59376397/312500000) := imul_nn (834156947/5000000000) (59376397/312500000) hp18 hc18 (by norm_num)
  have hi18 : (-1142124479/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-57987917/625000000) := imul_px (-1142124479/10000000000) (-57987917/625000000) hp18 hs18 (by norm_num)
  have hS18 : (842014531/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (26468933/50000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (-206210483/250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (-4591969107/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp195 rp196 h1 h2
  have hx19r : (5976383740352817464781/94208000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (373928660104483439403/5888000000000000000) := imul_nn (5976383740352817464781/94208000000000000000) (373928660104483439403/5888000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 10 (317815/524288) (353929/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (41/64) (18057/524288) (by norm_num) hx19
  have hc19r : (1951653983/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ≤ (1644615241/2000000000) := cos_encl2 _ (41/64) (isub (1951653983/2500000000) (1644615241/2000000000) (imul_nn (2003117149/2500000000) (8017223541/10000000000) pt194.1 hd19.1 (by norm_num)) (imul_px (-25731583/1250000000) (25731583/1250000000) pt194.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (5697300309/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ≤ (781635937/1250000000) := sin_encl2 _ (41/64) (iadd (5697300309/10000000000) (781635937/1250000000) (imul_nn (5973421459/10000000000) (2988483173/5000000000) pt194.2 hd19.1 (by norm_num)) (imul_px (-5522423/200000000) (5522423/200000000) pt194.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (1951653983/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (1644615241/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (5697300309/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (781635937/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (1489922117/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (860333357/5000000000) := imul_nn (1489922117/10000000000) (860333357/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (271837817/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (1308449447/10000000000) := imul_nn (271837817/2500000000) (1308449447/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (3173951179/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (3507226657/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (-1790267013/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (-164175983/500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp198 rp199 h1 h2
  have hx20r : (6080494714543821063231/94208000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3043541164908549441633/47104000000000000000) := imul_nn (6080494714543821063231/94208000000000000000) (3043541164908549441633/47104000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 10 (1794569/1048576) (1868279/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (3577/2048) (36855/1048576) (by norm_num) hx20
  have hc20r : (-130929881/625000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ≤ (-350419363/2500000000) := cos_encl2 _ (3577/2048) (isub (-130929881/625000000) (-350419363/2500000000) (imul_py (-1748817879/10000000000) (-1747737669/10000000000) pt197.1 hd20.1 (by norm_num)) (imul_px (-346060217/10000000000) (346060217/10000000000) pt197.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (97783459/100000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ≤ (2476840311/2500000000) := sin_encl2 _ (3577/2048) (iadd (97783459/100000000) (2476840311/2500000000) (imul_nn (9839812769/10000000000) (15753431/16000000) pt197.2 hd20.1 (by norm_num)) (imul_nx (-61466869/10000000000) (61466869/10000000000) pt197.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-130929881/625000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-350419363/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (97783459/100000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (2476840311/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-85313321/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-259907271/10000000000) := imul_px (-85313321/2000000000) (-259907271/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (1813158369/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (2017372493/10000000000) := imul_nn (1813158369/10000000000) (2017372493/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (1373692287/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (6754546043/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (-5347909683/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (-1266147167/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_py (-1583096729/5000000000) (-1201980751/10000000000) hM hS20 (by norm_num)
  have e2 := imul_px (-115345978551/10000000000) (-27279243393/10000000000) hT hI20 (by norm_num)
  have e3 := icmul (-85313321/100000000) (-259907271/500000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (-127043504109/10000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (-8419842391/2500000000) := iadd (-127043504109/10000000000) (-8419842391/2500000000) (iadd (-118512172009/10000000000) (-1780076509/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (59192623451/10000000000) (7284245333/500000000) hT hS20 (by norm_num)
  have f2 := imul_nx (110787877/2000000000) (313354083/1250000000) hM hI20 (by norm_num)
  have f3 := icmul (1813158369/500000000) (2017372493/500000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (16338340927/10000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (21773559979/2000000000) := isub (16338340927/10000000000) (21773559979/2000000000) (isub (56685790787/10000000000) (5805238691/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (113709431/10000000000) (199953097/10000000000) hM hr20 (by norm_num)
  have u2 := imul_nn (19532322051/5000000000) (43511543407/10000000000) hT hi20 (by norm_num)
  have hY := iadd (39178353533/10000000000) (5463937063/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4600184501/5000000000) (-5599723231/10000000000) hT hr20 (by norm_num)
  have v2 := imul_py (-945643357/10000000000) (-396628393/5000000000) hM hi20 (by norm_num)
  have hYI := isub (-1050889027/1250000000) (-2327039937/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2327302726683/5000000000) (-580528676697/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (2693135137/2000000000) (2696052883/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (60353449639/5000000000) (99274962293/5000000000) hw hr20 (by norm_num)
  have g2 := imul_nn (76298133/312500000) (2719471463/5000000000) hwi hi20 (by norm_num)
  have hZ := iadd (61574219767/5000000000) (25498608439/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-575023063/5000000000) (-349982701/10000000000) hwi hr20 (by norm_num)
  have g4 := imul_py (-939007300739/10000000000) (-421036171439/5000000000) hw hi20 (by norm_num)
  have hZI := isub (52557643547/625000000) (469328659019/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-148386133863/10000000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (-10483718543/2000000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (22169223767/10000000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (58491214081/5000000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10483718543/2000000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_neg (d := (10483718543/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (22169223767/10000000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (17/32) (9/16) (1015959/47104) (3416237/16777216) (10483718543/2000000000) (22169223767/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (1015959/47104) ≤ t) (h4 : t ≤ (2034117/94208)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1015959/47104) ≤ t ∧ t ≤ (2034117/94208) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (352104558206777652213/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (704971231740430986789/47104000000000000000) := imul_nn (352104558206777652213/23552000000000000000) (704971231740430986789/47104000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2499071/1048576) (2516481/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2449/1024) (8705/1048576) (by norm_num) hx2
  have hc2r : (-3686768359/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-290404399/400000000) := cos_encl2 _ (2449/1024) (isub (-3686768359/5000000000) (-290404399/400000000) (imul_py (-914618677/1250000000) (-7316697277/10000000000) pt200.1 hd2.1 (by norm_num)) (imul_px (-28293651/5000000000) (28293651/5000000000) pt200.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (844418019/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (687706579/1000000000) := sin_encl2 _ (2449/1024) (iadd (844418019/1250000000) (687706579/1000000000) (imul_nn (6816087527/10000000000) (1363264483/2000000000) pt200.2 hd2.1 (by norm_num)) (imul_nx (-485947/80000000) (485947/80000000) pt200.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3686768359/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-290404399/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (844418019/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (687706579/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1303469761/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-63479653/125000000) := imul_px (-1303469761/2500000000) (-63479653/125000000) hp2 hc2 (by norm_num)
  have hi2 : (236264687/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2431410501/5000000000) := imul_nn (236264687/500000000) (2431410501/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1196530239/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (61520347/125000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (236264687/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2431410501/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (558072521091008746851/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2234705932790518238883/94208000000000000000) := imul_nn (558072521091008746851/23552000000000000000) (2234705932790518238883/94208000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5080739/1048576) (5108061/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4975/1024) (13661/1048576) (by norm_num) hx3
  have hc3r : (165736691/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (49493981/312500000) := cos_encl2 _ (4975/1024) (isub (165736691/1250000000) (49493981/312500000) (imul_nn (1454788723/10000000000) (1454912197/10000000000) pt201.1 hd3.1 (by norm_num)) (imul_nx (-25779039/2000000000) (25779039/2000000000) pt201.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2478137559/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2468450247/2500000000) := sin_encl2 _ (4975/1024) (iadd (-2478137559/2500000000) (-2468450247/2500000000) (imul_py (-9893595429/10000000000) (-1978551159/2000000000) pt201.2 hd3.1 (by norm_num)) (imul_px (-18954807/10000000000) (18954807/10000000000) pt201.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (165736691/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (49493981/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2478137559/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2468450247/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (752476419/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (914411891/10000000000) := imul_nn (752476419/10000000000) (914411891/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5723015217/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1400904797/2500000000) := imul_px (-5723015217/10000000000) (-1400904797/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (44308779/80000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5836039651/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-997721477/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-370399093/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (704209116414027725361/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (140994246347995882563/4710400000000000000) := imul_nn (704209116414027725361/23552000000000000000) (140994246347995882563/4710400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2499511/524288) (2516553/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (9797/2048) (8521/524288) (by norm_num) hx4
  have hc4r : (34388371/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (17490649/200000000) := cos_encl2 _ (9797/2048) (isub (34388371/625000000) (17490649/200000000) (imul_nn (712326147/10000000000) (712420239/10000000000) pt202.1 hd4.1 (by norm_num)) (imul_nx (-162112211/10000000000) (162112211/10000000000) pt202.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2496542303/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9961694599/10000000000) := sin_encl2 _ (9797/2048) (iadd (-2496542303/2500000000) (-9961694599/10000000000) (imul_py (-9974590589/10000000000) (-4986636611/5000000000) pt202.2 hd4.1 (by norm_num)) (imul_px (-11578623/10000000000) (11578623/10000000000) pt202.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (34388371/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (17490649/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2496542303/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9961694599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (269211913/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (43726633/1000000000) := imul_nn (269211913/10000000000) (43726633/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4993085797/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-487411657/1000000000) := imul_px (-4993085797/10000000000) (-487411657/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (725976161/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6273305981/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2995403637/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1403728689/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (1635122932077687912153/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (327378501812852455383/9420800000000000000) := imul_nn (1635122932077687912153/47104000000000000000) (327378501812852455383/9420800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (864317/262144) (874179/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6791/2048) (4931/262144) (by norm_num) hx5
  have hc5r : (-1976212613/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9814070273/10000000000) := cos_encl2 _ (6791/2048) (isub (-1976212613/2000000000) (-9814070273/10000000000) (imul_py (-9848437829/10000000000) (-9846695509/10000000000) pt203.1 hd5.1 (by norm_num)) (imul_nx (-8156309/2500000000) (8156309/2500000000) pt203.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1919688977/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1548878537/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1919688977/10000000000) (-1548878537/10000000000) (imul_py (-86721859/500000000) (-867065167/5000000000) pt203.2 hd5.1 (by norm_num)) (imul_nx (-185251797/10000000000) (185251797/10000000000) pt203.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1976212613/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9814070273/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1919688977/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1548878537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-883789491/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4279988641/10000000000) := imul_px (-883789491/2000000000) (-4279988641/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-858511343/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-675477387/10000000000) := imul_px (-858511343/10000000000) (-675477387/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1388861833/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (99665867/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-6849318617/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-6290392143/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (1820354158596516624039/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (728929679253914783313/18841600000000000000) := imul_nn (1820354158596516624039/47104000000000000000) (728929679253914783313/18841600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (496139/524288) (518133/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1981/2048) (10997/524288) (by norm_num) hx6
  have hc6r : (2750711093/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2924033489/5000000000) := cos_encl2 _ (1981/2048) (isub (2750711093/5000000000) (2924033489/5000000000) (imul_nn (2837060177/5000000000) (567536881/1000000000) pt204.1 hd6.1 (by norm_num)) (imul_px (-21587271/1250000000) (21587271/1250000000) pt204.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (811262707/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8352521257/10000000000) := sin_encl2 _ (1981/2048) (iadd (811262707/1000000000) (8352521257/10000000000) (imul_nn (2057917143/2500000000) (1646695951/2000000000) pt204.2 hd6.1 (by norm_num)) (imul_px (-59520751/5000000000) (59520751/5000000000) pt204.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2750711093/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2924033489/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (811262707/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8352521257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2183939427/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2387464131/10000000000) := imul_nn (2183939427/10000000000) (2387464131/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (64410567/200000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (681980729/2000000000) := imul_nn (64410567/200000000) (681980729/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (178640063/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4380781471/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3628790267/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1440244249/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (1976964929123137834461/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (989552228666939627967/23552000000000000000) := imul_nn (1976964929123137834461/47104000000000000000) (989552228666939627967/23552000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2239285/524288) (2263243/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4397/1024) (11979/524288) (by norm_num) hx7
  have hc7r : (-1068039347/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-770711959/2000000000) := cos_encl2 _ (4397/1024) (isub (-1068039347/2500000000) (-770711959/2000000000) (imul_py (-2031694451/5000000000) (-4062328281/10000000000) pt205.1 hd7.1 (by norm_num)) (imul_nx (-104384243/5000000000) (104384243/5000000000) pt205.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1846013057/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9041998629/10000000000) := sin_encl2 _ (4397/1024) (iadd (-1846013057/2000000000) (-9041998629/10000000000) (imul_py (-182744489/200000000) (-1141854933/1250000000) pt205.2 hd7.1 (by norm_num)) (imul_nx (-18568167/2000000000) (18568167/2000000000) pt205.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1068039347/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-770711959/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1846013057/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9041998629/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-807362163/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-706444863/5000000000) := imul_px (-807362163/5000000000) (-706444863/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-5450997/15625000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-1657603313/5000000000) := imul_px (-5450997/15625000) (-1657603313/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (979038467/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (593578349/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7117428347/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1548923781/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (2112627349242554581059/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (4229827390438975363059/94208000000000000000) := imul_nn (2112627349242554581059/47104000000000000000) (4229827390438975363059/94208000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (909801/1048576) (961047/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1827/2048) (25623/1048576) (by norm_num) hx8
  have hc8r : (3042893197/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6468073187/10000000000) := cos_encl2 _ (1827/2048) (isub (3042893197/5000000000) (6468073187/10000000000) (imul_nn (6275992633/10000000000) (1569466737/2500000000) pt206.1 hd8.1 (by norm_num)) (imul_px (-190206239/10000000000) (190206239/10000000000) pt206.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3814062173/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7937260163/10000000000) := sin_encl2 _ (1827/2048) (iadd (3814062173/5000000000) (7937260163/10000000000) (imul_nn (1945382571/2500000000) (311354169/400000000) pt206.2 hd8.1 (by norm_num)) (imul_px (-76702969/5000000000) (76702969/5000000000) pt206.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (3042893197/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (6468073187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3814062173/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7937260163/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2082863231/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2286810131/10000000000) := imul_nn (2082863231/10000000000) (2286810131/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1305364557/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1403123189/5000000000) := imul_nn (1305364557/5000000000) (1403123189/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (808188033/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1313675469/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4506699233/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1694724373/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (558072521091244449339/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (4469411865579232215987/94208000000000000000) := imul_nn (558072521091244449339/11776000000000000000) (4469411865579232215987/94208000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (893483/262144) (906965/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (7033/2048) (6741/262144) (by norm_num) hx9
  have hc9r : (-9649436079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2374494837/2500000000) := cos_encl2 _ (7033/2048) (isub (-9649436079/10000000000) (-2374494837/2500000000) (imul_py (-9575290641/10000000000) (-4786062393/5000000000) pt207.1 hd9.1 (by norm_num)) (imul_nx (-37072719/5000000000) (37072719/5000000000) pt207.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3129595071/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2636186959/10000000000) := sin_encl2 _ (7033/2048) (iadd (-3129595071/10000000000) (-2636186959/10000000000) (imul_py (-720841919/2500000000) (-1441207177/5000000000) pt207.2 hd9.1 (by norm_num)) (imul_nx (-49245479/2000000000) (49245479/2000000000) pt207.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9649436079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2374494837/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3129595071/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2636186959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-3216480227/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1529571371/5000000000) := imul_px (-3216480227/10000000000) (-1529571371/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-208639771/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-106134051/1250000000) := imul_px (-208639771/2000000000) (-106134051/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (412229969/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1097779567/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-693737261/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2119260577/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (233933204849218704249/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (101820162643643136951/2048000000000000000) := imul_nn (233933204849218704249/4710400000000000000) (101820162643643136951/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (186137/32768) (187911/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (11689/2048) (887/32768) (by norm_num) hx10
  have hc10r : (4118932447/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8535662789/10000000000) := cos_encl2 _ (11689/2048) (isub (4118932447/5000000000) (8535662789/10000000000) (imul_nn (8385227239/10000000000) (2097075111/2500000000) pt208.1 hd10.1 (by norm_num)) (imul_nx (-29472469/2000000000) (29472469/2000000000) pt208.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-5670997517/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5214875683/10000000000) := sin_encl2 _ (11689/2048) (iadd (-5670997517/10000000000) (-5214875683/10000000000) (imul_py (-2721966921/5000000000) (-2720969679/5000000000) pt208.2 hd10.1 (by norm_num)) (imul_px (-9082547/400000000) (9082547/400000000) pt208.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4118932447/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8535662789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-5670997517/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-5214875683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2512982417/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (269921483/1000000000) := imul_nn (2512982417/10000000000) (269921483/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1793327709/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-24856431/156250000) := imul_px (-1793327709/10000000000) (-24856431/156250000) hp10 hs10 (by norm_num)
  have hS10 : (667488471/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1223693491/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7343225797/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2914666369/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (1218081641728004124603/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (4877599538620618455771/94208000000000000000) := imul_nn (1218081641728004124603/23552000000000000000) (4877599538620618455771/94208000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (190491/131072) (197861/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (1517/1024) (3685/131072) (by norm_num) hx11
  have hc11r : (611947391/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1172343381/10000000000) := cos_encl2 _ (1517/1024) (isub (611947391/10000000000) (1172343381/10000000000) (imul_nn (891969059/10000000000) (892321713/10000000000) pt209.1 hd11.1 (by norm_num)) (imul_px (-70005417/2500000000) (70005417/2500000000) pt209.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9931085203/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (199703911/200000000) := sin_encl2 _ (1517/1024) (iadd (9931085203/10000000000) (199703911/200000000) (imul_nn (9956172221/10000000000) (2490027133/2500000000) pt209.2 hd11.1 (by norm_num)) (imul_px (-12543509/5000000000) (12543509/5000000000) pt209.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (611947391/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1172343381/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9931085203/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (199703911/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (88861937/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (353474973/10000000000) := imul_nn (88861937/5000000000) (353474973/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (576844011/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1505325477/5000000000) := imul_nn (576844011/2000000000) (1505325477/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (3515166229/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5248248937/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-2229502871/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-352335223/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (2524563275011014738417/47104000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (5054590859748633662481/94208000000000000000) := imul_nn (2524563275011014738417/47104000000000000000) (5054590859748633662481/94208000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3491469/1048576) (3552627/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6879/2048) (30579/1048576) (by norm_num) hx12
  have hc12r : (-9827714593/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9697820989/10000000000) := cos_encl2 _ (6879/2048) (isub (-9827714593/10000000000) (-9697820989/10000000000) (imul_py (-976484391/1000000000) (-1220086459/1250000000) pt210.1 hd12.1 (by norm_num)) (imul_nx (-62870683/10000000000) (62870683/10000000000) pt210.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2440647477/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1870198041/10000000000) := sin_encl2 _ (6879/2048) (iadd (-2440647477/10000000000) (-1870198041/10000000000) (imul_py (-17247049/80000000) (-2154964393/10000000000) pt210.2 hd12.1 (by norm_num)) (imul_nx (-17797897/625000000) (17797897/625000000) pt210.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9827714593/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9697820989/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2440647477/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1870198041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-141850927/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2692905187/10000000000) := imul_px (-141850927/500000000) (-2692905187/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-704554663/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-519319341/10000000000) := imul_px (-704554663/10000000000) (-519319341/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (678147689/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (81771/320000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-1032712081/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-26704009/80000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (2605883384256312699441/47104000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (521740709215340572431/9420800000000000000) := imul_nn (2605883384256312699441/47104000000000000000) (521740709215340572431/9420800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5302045/1048576) (5364963/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (10417/2048) (31459/1048576) (by norm_num) hx13
  have hc13r : (3372843313/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3933034217/10000000000) := cos_encl2 _ (10417/2048) (isub (3372843313/10000000000) (3933034217/10000000000) (imul_nn (1826058289/5000000000) (456720119/1250000000) pt211.1 hd13.1 (by norm_num)) (imul_nx (-55854653/2000000000) (55854653/2000000000) pt211.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9418218659/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1838958337/2000000000) := sin_encl2 _ (10417/2048) (iadd (-9418218659/10000000000) (-1838958337/2000000000) (imul_py (-9308599837/10000000000) (-9304410507/10000000000) pt211.2 hd13.1 (by norm_num)) (imul_px (-54809411/5000000000) (54809411/5000000000) pt211.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (3372843313/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3933034217/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9418218659/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1838958337/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (449354267/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (272707003/2500000000) := imul_nn (449354267/5000000000) (272707003/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2612145271/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-306248949/1250000000) := imul_px (-2612145271/10000000000) (-306248949/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (1576856223/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1823085881/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1943926419/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-5787992717/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (33514675569220436661/588800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (671018922268352282223/11776000000000000000) := imul_nn (33514675569220436661/588800000000000000) (671018922268352282223/11776000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (48685/131072) (56787/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (103/256) (4051/131072) (by norm_num) hx14
  have hc14r : (2269009951/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (1165310099/1250000000) := cos_encl2 _ (103/256) (isub (2269009951/2500000000) (1165310099/1250000000) (imul_nn (9197062937/10000000000) (9201457659/10000000000) pt212.1 hd14.1 (by norm_num)) (imul_px (-121023133/10000000000) (121023133/10000000000) pt212.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (3629503379/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2100073279/5000000000) := sin_encl2 _ (103/256) (iadd (3629503379/10000000000) (2100073279/5000000000) (imul_nn (1956944931/5000000000) (156630403/400000000) pt212.2 hd14.1 (by norm_num)) (imul_px (-284386483/10000000000) (284386483/10000000000) pt212.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2269009951/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1165310099/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (3629503379/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2100073279/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (290960433/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (2491539137/10000000000) := imul_nn (290960433/1250000000) (2491539137/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (18616787/200000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1122536991/10000000000) := imul_nn (18616787/200000000) (1122536991/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (3904539687/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (6137710899/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3422433163/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-2332727863/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (2751267974260646183889/47104000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (21517542777020478903/368000000000000000) := imul_nn (2751267974260646183889/47104000000000000000) (21517542777020478903/368000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (121851/65536) (126021/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (3873/2048) (2085/65536) (by norm_num) hx15
  have hc15r : (-1725318787/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1422558559/5000000000) := cos_encl2 _ (3873/2048) (isub (-1725318787/5000000000) (-1422558559/5000000000) (imul_py (-3148674093/10000000000) (-3147080599/10000000000) pt213.1 hd15.1 (by norm_num)) (imul_px (-301963481/10000000000) (301963481/10000000000) pt213.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (4693189761/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9591530401/10000000000) := sin_encl2 _ (3873/2048) (iadd (4693189761/5000000000) (9591530401/10000000000) (imul_nn (9486553251/10000000000) (9268903/9765625) pt213.2 hd15.1 (by norm_num)) (imul_nx (-100173729/10000000000) (100173729/10000000000) pt213.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-1725318787/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1422558559/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (4693189761/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (9591530401/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-6960557/78125000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-704170563/10000000000) := imul_px (-6960557/78125000) (-704170563/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (2323142381/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (495304781/2000000000) := imul_nn (2323142381/10000000000) (495304781/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (3013588391/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (339596271/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-904344789/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-2188931821/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (1408418232828525839739/23552000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1409942463479509285773/23552000000000000000) := imul_nn (1408418232828525839739/23552000000000000000) (1409942463479509285773/23552000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (1704823/524288) (1738889/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (3363/1024) (17033/524288) (by norm_num) hx16
  have hc16r : (-1988936697/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9847126367/10000000000) := cos_encl2 _ (3363/1024) (isub (-1988936697/2000000000) (-9847126367/10000000000) (imul_py (-9898516803/10000000000) (-9893293049/10000000000) pt214.1 hd16.1 (by norm_num)) (imul_nx (-23083341/5000000000) (23083341/5000000000) pt214.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-108914087/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-549356011/5000000000) := sin_encl2 _ (3363/1024) (iadd (-108914087/625000000) (-549356011/5000000000) (imul_py (-177630459/1250000000) (-710146871/5000000000) pt214.2 hd16.1 (by norm_num)) (imul_nx (-8039543/250000000) (8039543/250000000) pt214.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-1988936697/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9847126367/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-108914087/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-549356011/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-2486172057/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-471481759/2000000000) := imul_px (-2486172057/10000000000) (-471481759/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (-108914139/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-26303241/1000000000) := imul_px (-108914139/2500000000) (-26303241/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (263708167/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3076131541/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-4957380501/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-2451964231/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1538065771/10000000000) (-127733643/5000000000) hM hS16 (by norm_num)
  have e2 := imul_px (-21407718989/2000000000) (-52885001871/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-2486172057/625000000) (-471481759/125000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (-37088853407/2500000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (-90859009877/10000000000) := iadd (-37088853407/2500000000) (-90859009877/10000000000) (iadd (-27144165179/2500000000) (-53140469157/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5687769311/5000000000) (66419109437/10000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (593835087/5000000000) (2478690251/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (-108914139/156250000) (-26303241/62500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (13105366931/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (72201944159/10000000000) := isub (13105366931/10000000000) (72201944159/10000000000) (isub (8896848371/10000000000) (65231439263/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (228373977/2000000000) (1243086029/10000000000) hM hr16 (by norm_num)
  have u2 := imul_px (-1175824249/1250000000) (-2836597149/5000000000) hT hi16 (by norm_num)
  have hY := iadd (-8264724107/10000000000) (-4430108269/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-53680842881/10000000000) (-2033823609/400000000) hT hr16 (by norm_num)
  have v2 := imul_nx (127406323/10000000000) (108914139/5000000000) hM hi16 (by norm_num)
  have hYI := isub (-53898671159/10000000000) (-12743249137/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-31/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2332310648177/5000000000) (-930878121923/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (6747426573/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (1097230135847/10000000000) (1159705112349/10000000000) hw hr16 (by norm_num)
  have g2 := imul_px (-293956063/10000000000) (0) hwi hi16 (by norm_num)
  have hZ := iadd (137117022473/1250000000) (1159705112349/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1677526341/10000000000) (0) hwi hr16 (by norm_num)
  have g4 := imul_nx (15303194739/1250000000) (101608642451/5000000000) hw hi16 (by norm_num)
  have hZI := isub (-204894811243/10000000000) (-15303194739/1250000000) g3 g4 (by norm_num)
  have hPR2 : (-5617086009/400000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (-80686517029/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (37524704729/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (788109173/80000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (80686517029/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_neg (d := (80686517029/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (37524704729/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (1/2) (33/64) (2034117/94208) (2097153/8388608) (80686517029/10000000000) (37524704729/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

end RB2_H2_c0
end EM

#print axioms EM.RB2_H2_c0.tile0
#print axioms EM.RB2_H2_c0.tile1
#print axioms EM.RB2_H2_c0.tile2
#print axioms EM.RB2_H2_c0.tile3
#print axioms EM.RB2_H2_c0.tile4
#print axioms EM.RB2_H2_c0.tile5
#print axioms EM.RB2_H2_c0.tile6
#print axioms EM.RB2_H2_c0.tile7
