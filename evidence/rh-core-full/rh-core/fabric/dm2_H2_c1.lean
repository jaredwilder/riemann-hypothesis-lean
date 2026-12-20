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
namespace RB2_H2_c1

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

theorem pt0 : ((-914618677/1250000000) ≤ Real.cos (2449/1024) ∧ Real.cos (2449/1024) ≤ (-1463389883/2000000000)) ∧ ((3408161207/5000000000) ≤ Real.sin (2449/1024) ∧ Real.sin (2449/1024) ≤ (1363264483/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((363728049/2500000000) ≤ Real.cos (4975/1024) ∧ Real.cos (4975/1024) ≤ (1454912197/10000000000)) ∧ ((-9893595429/10000000000) ≤ Real.sin (4975/1024) ∧ Real.sin (4975/1024) ≤ (-2473398857/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((356210119/5000000000) ≤ Real.cos (9797/2048) ∧ Real.cos (9797/2048) ≤ (712420239/10000000000)) ∧ ((-9974590589/10000000000) ≤ Real.sin (9797/2048) ∧ Real.sin (9797/2048) ≤ (-2493647647/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9848437829/10000000000) ≤ Real.cos (6791/2048) ∧ Real.cos (6791/2048) ≤ (-2462109457/2500000000)) ∧ ((-86721859/500000000) ≤ Real.sin (6791/2048) ∧ Real.sin (6791/2048) ≤ (-1734437179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((5675368809/10000000000) ≤ Real.cos (1981/2048) ∧ Real.cos (1981/2048) ≤ (567536881/1000000000)) ∧ ((4116739877/5000000000) ≤ Real.sin (1981/2048) ∧ Real.sin (1981/2048) ≤ (1646695951/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2031694451/5000000000) ≤ Real.cos (4397/1024) ∧ Real.cos (4397/1024) ≤ (-4063388901/10000000000)) ∧ ((-182744489/200000000) ≤ Real.sin (4397/1024) ∧ Real.sin (4397/1024) ≤ (-9137224449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((6277866947/10000000000) ≤ Real.cos (1827/2048) ∧ Real.cos (1827/2048) ≤ (1569466737/2500000000)) ∧ ((486490889/625000000) ≤ Real.sin (1827/2048) ∧ Real.sin (1827/2048) ≤ (311354169/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 34 64 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 33 64 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-9575290641/10000000000) ≤ Real.cos (7033/2048) ∧ Real.cos (7033/2048) ≤ (-119691133/125000000)) ∧ ((-720841919/2500000000) ≤ Real.sin (7033/2048) ∧ Real.sin (7033/2048) ≤ (-115334707/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 34 64 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 33 64 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((8388300443/10000000000) ≤ Real.cos (11689/2048) ∧ Real.cos (11689/2048) ≤ (2097075111/2500000000)) ∧ ((-2721966921/5000000000) ≤ Real.sin (11689/2048) ∧ Real.sin (11689/2048) ≤ (-5443933841/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 34 64 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 33 64 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((55770107/625000000) ≤ Real.cos (1517/1024) ∧ Real.cos (1517/1024) ≤ (892321713/10000000000)) ∧ ((9960108531/10000000000) ≤ Real.sin (1517/1024) ∧ Real.sin (1517/1024) ≤ (2490027133/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 34 64 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 33 64 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-976484391/1000000000) ≤ Real.cos (6879/2048) ∧ Real.cos (6879/2048) ≤ (-9764843909/10000000000)) ∧ ((-17247049/80000000) ≤ Real.sin (6879/2048) ∧ Real.sin (6879/2048) ≤ (-538970281/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 34 64 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 33 64 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((3653760951/10000000000) ≤ Real.cos (10417/2048) ∧ Real.cos (10417/2048) ≤ (456720119/1250000000)) ∧ ((-9308599837/10000000000) ≤ Real.sin (10417/2048) ∧ Real.sin (10417/2048) ≤ (-2327149959/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 34 64 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 33 64 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((4600728829/5000000000) ≤ Real.cos (103/256) ∧ Real.cos (103/256) ≤ (9201457659/10000000000)) ∧ ((1957880037/5000000000) ≤ Real.sin (103/256) ∧ Real.sin (103/256) ≤ (156630403/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 34 64 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 33 64 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-3148674093/10000000000) ≤ Real.cos (3873/2048) ∧ Real.cos (3873/2048) ≤ (-787168523/2500000000)) ∧ ((9491356671/10000000000) ≤ Real.sin (3873/2048) ∧ Real.sin (3873/2048) ≤ (9268903/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 34 64 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 33 64 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9898516803/10000000000) ≤ Real.cos (3363/1024) ∧ Real.cos (3363/1024) ≤ (-4949258401/5000000000)) ∧ ((-177630459/1250000000) ≤ Real.sin (3363/1024) ∧ Real.sin (3363/1024) ≤ (-1421043671/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 34 64 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 33 64 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-1857274381/2500000000) ≤ Real.cos (1233/512) ∧ Real.cos (1233/512) ≤ (-7429097523/10000000000)) ∧ ((6693915893/10000000000) ≤ Real.sin (1233/512) ∧ Real.sin (1233/512) ≤ (3346957947/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((427607971/2500000000) ≤ Real.cos (10003/2048) ∧ Real.cos (10003/2048) ≤ (342086377/2000000000)) ∧ ((-9852635321/10000000000) ≤ Real.sin (10003/2048) ∧ Real.sin (10003/2048) ≤ (-246315883/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((516720729/5000000000) ≤ Real.cos (9863/2048) ∧ Real.cos (9863/2048) ≤ (1033441459/10000000000)) ∧ ((-9946456593/10000000000) ≤ Real.sin (9863/2048) ∧ Real.sin (9863/2048) ≤ (-621653537/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-9776282443/10000000000) ≤ Real.cos (1717/512) ∧ Real.cos (1717/512) ≤ (-4888141221/5000000000)) ∧ ((-525850597/2500000000) ≤ Real.sin (1717/512) ∧ Real.sin (1717/512) ≤ (-2103402387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((5324725507/10000000000) ≤ Real.cos (2067/2048) ∧ Real.cos (2067/2048) ≤ (1331181377/2500000000)) ∧ ((846447271/1000000000) ≤ Real.sin (2067/2048) ∧ Real.sin (2067/2048) ≤ (8464472711/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-3644419897/10000000000) ≤ Real.cos (8887/2048) ∧ Real.cos (8887/2048) ≤ (-455552487/1250000000)) ∧ ((-931226093/1000000000) ≤ Real.sin (8887/2048) ∧ Real.sin (8887/2048) ≤ (-9312260929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((1178092927/2000000000) ≤ Real.cos (1927/2048) ∧ Real.cos (1927/2048) ≤ (1472616159/2500000000)) ∧ ((808099167/1000000000) ≤ Real.sin (1927/2048) ∧ Real.sin (1927/2048) ≤ (8080991671/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 17 32 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 16 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-9414944607/10000000000) ≤ Real.cos (3569/1024) ∧ Real.cos (3569/1024) ≤ (-4707472303/5000000000)) ∧ ((-421285571/1250000000) ≤ Real.sin (3569/1024) ∧ Real.sin (3569/1024) ≤ (-3370284567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 17 32 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 16 32 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((8668462017/10000000000) ≤ Real.cos (11799/2048) ∧ Real.cos (11799/2048) ≤ (4334231009/5000000000)) ∧ ((-4985756337/10000000000) ≤ Real.sin (11799/2048) ∧ Real.sin (11799/2048) ≤ (-311609771/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 17 32 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 16 32 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((336805807/10000000000) ≤ Real.cos (787/512) ∧ Real.cos (787/512) ≤ (21050363/625000000)) ∧ ((4997163241/5000000000) ≤ Real.sin (787/512) ∧ Real.sin (787/512) ≤ (9994326483/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 17 32 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 16 32 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-9623166287/10000000000) ≤ Real.cos (3499/1024) ∧ Real.cos (3499/1024) ≤ (-4811583143/5000000000)) ∧ ((-42489287/156250000) ≤ Real.sin (3499/1024) ∧ Real.sin (3499/1024) ≤ (-2719314367/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 17 32 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 16 32 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((2100734129/5000000000) ≤ Real.cos (10539/2048) ∧ Real.cos (10539/2048) ≤ (4201468259/10000000000)) ∧ ((-4537280697/5000000000) ≤ Real.sin (10539/2048) ∧ Real.sin (10539/2048) ≤ (-9074561393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 17 32 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 16 32 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((8943289709/10000000000) ≤ Real.cos (475/1024) ∧ Real.cos (475/1024) ≤ (894328971/1000000000)) ∧ ((559262477/1250000000) ≤ Real.sin (475/1024) ∧ Real.sin (475/1024) ≤ (4474099817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 17 32 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 16 32 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-3744406971/10000000000) ≤ Real.cos (4003/2048) ∧ Real.cos (4003/2048) ≤ (-374440697/1000000000)) ∧ ((9272508637/10000000000) ≤ Real.sin (4003/2048) ∧ Real.sin (4003/2048) ≤ (4636254319/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 17 32 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 16 32 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-489321819/500000000) ≤ Real.cos (3429/1024) ∧ Real.cos (3429/1024) ≤ (-9786436379/10000000000)) ∧ ((-2055641749/10000000000) ≤ Real.sin (3429/1024) ∧ Real.sin (3429/1024) ≤ (-513910437/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 17 32 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 16 32 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-134179431/2500000000) ≤ Real.cos (9541/2048) ∧ Real.cos (9541/2048) ≤ (-536717723/10000000000)) ∧ ((-9985586317/10000000000) ≤ Real.sin (9541/2048) ∧ Real.sin (9541/2048) ≤ (-2496396579/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 17 32 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 16 32 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((1849727697/2000000000) ≤ Real.cos (12069/2048) ∧ Real.cos (12069/2048) ≤ (4624319243/5000000000)) ∧ ((-76059677/200000000) ≤ Real.sin (12069/2048) ∧ Real.sin (12069/2048) ≤ (-3802983849/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (17/32) 17 32 (3612901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 16 32 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((3560469121/5000000000) ≤ Real.cos (797/1024) ∧ Real.cos (797/1024) ≤ (7120938243/10000000000)) ∧ ((140416863/200000000) ≤ Real.sin (797/1024) ∧ Real.sin (797/1024) ≤ (7020843151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (17/32) 17 32 (3510603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 16 32 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-3102292227/10000000000) ≤ Real.cos (3863/2048) ∧ Real.cos (3863/2048) ≤ (-1551146113/5000000000)) ∧ ((9506617849/10000000000) ≤ Real.sin (3863/2048) ∧ Real.sin (3863/2048) ≤ (190132357/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 20 (by norm_num) (17/32) 17 32 (427029/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 16 32 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 18 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 17 32 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 18 32 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 17 32 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 18 32 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 17 32 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 18 32 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 17 32 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 18 32 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 17 32 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 18 32 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 17 32 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 18 32 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 17 32 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 18 32 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 17 32 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 18 32 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 17 32 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-599076421/5000000000) ≤ Real.cos (9405/2048) ∧ Real.cos (9405/2048) ≤ (-1198152841/10000000000)) ∧ ((-1985592403/2000000000) ≤ Real.sin (9405/2048) ∧ Real.sin (9405/2048) ≤ (-4963981007/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (9/16) 18 32 (1704363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((17:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (465537/2097152) :=
  rpow_hi 17 (by norm_num) (17/32) 17 32 (465537/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((17522633/19531250) ≤ Real.cos (11931/2048) ∧ Real.cos (11931/2048) ≤ (8971588097/10000000000)) ∧ ((-13803379/31250000) ≤ Real.sin (11931/2048) ∧ Real.sin (11931/2048) ≤ (-4417081279/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 18 (by norm_num) (9/16) 18 32 (3300873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((18:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1806453/8388608) :=
  rpow_hi 18 (by norm_num) (17/32) 17 32 (1806453/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-7093521611/10000000000) ≤ Real.cos (151/64) ∧ Real.cos (151/64) ≤ (-709352161/1000000000)) ∧ ((1409708497/2000000000) ≤ Real.sin (151/64) ∧ Real.sin (151/64) ≤ (3524271243/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((945982639/10000000000) ≤ Real.cos (9845/2048) ∧ Real.cos (9845/2048) ≤ (11824783/125000000)) ∧ ((-995515529/1000000000) ≤ Real.sin (9845/2048) ∧ Real.sin (9845/2048) ≤ (-9955155289/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((63609767/10000000000) ≤ Real.cos (151/32) ∧ Real.cos (151/32) ≤ (7951221/1250000000)) ∧ ((-1249974711/1250000000) ≤ Real.sin (151/32) ∧ Real.sin (151/32) ≤ (-9999797687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 19 32 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 18 32 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((-2487726609/2500000000) ≤ Real.cos (6637/2048) ∧ Real.cos (6637/2048) ≤ (-1990181287/2000000000)) ∧ ((-6185483/62500000) ≤ Real.sin (6637/2048) ∧ Real.sin (6637/2048) ≤ (-989677279/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 19 32 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 18 32 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((1585565499/2500000000) ≤ Real.cos (905/1024) ∧ Real.cos (905/1024) ≤ (6342261997/10000000000)) ∧ ((3865737729/5000000000) ≤ Real.sin (905/1024) ∧ Real.sin (905/1024) ≤ (7731475459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 19 32 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 18 32 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((-4875347577/10000000000) ≤ Real.cos (269/64) ∧ Real.cos (269/64) ≤ (-609418447/1250000000)) ∧ ((-8731035793/10000000000) ≤ Real.sin (269/64) ∧ Real.sin (269/64) ≤ (-545689737/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 19 32 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 18 32 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((1399983823/2000000000) ≤ Real.cos (1629/2048) ∧ Real.cos (1629/2048) ≤ (1749979779/2500000000)) ∧ ((714150771/1000000000) ≤ Real.sin (1629/2048) ∧ Real.sin (1629/2048) ≤ (7141507711/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp157 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 19 32 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 18 32 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((-4910068087/5000000000) ≤ Real.cos (6823/2048) ∧ Real.cos (6823/2048) ≤ (-9820136173/10000000000)) ∧ ((-1888101041/10000000000) ≤ Real.sin (6823/2048) ∧ Real.sin (6823/2048) ≤ (-23601263/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 19 32 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 18 32 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((7756275219/10000000000) ≤ Real.cos (11469/2048) ∧ Real.cos (11469/2048) ≤ (387813761/500000000)) ∧ ((-6311908961/10000000000) ≤ Real.sin (11469/2048) ∧ Real.sin (11469/2048) ≤ (-39449431/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 19 32 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 18 32 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((2002917557/10000000000) ≤ Real.cos (701/512) ∧ Real.cos (701/512) ≤ (1001458779/5000000000)) ∧ ((4898681487/5000000000) ≤ Real.sin (701/512) ∧ Real.sin (701/512) ≤ (391894519/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 19 32 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 18 32 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt168 : ((-4974230289/5000000000) ≤ Real.cos (3321/1024) ∧ Real.cos (3321/1024) ≤ (-9948460577/10000000000)) ∧ ((-7921629/78125000) ≤ Real.sin (3321/1024) ∧ Real.sin (3321/1024) ≤ (-1013968511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp169 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 19 32 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 18 32 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt171 : ((1258362029/5000000000) ≤ Real.cos (2543/512) ∧ Real.cos (2543/512) ≤ (2516724059/10000000000)) ∧ ((-483906241/500000000) ≤ Real.sin (2543/512) ∧ Real.sin (2543/512) ≤ (-9678124819/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp172 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 19 32 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 18 32 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt174 : ((2403123783/2500000000) ≤ Real.cos (143/512) ∧ Real.cos (143/512) ≤ (9612495133/10000000000)) ∧ ((1378399191/5000000000) ≤ Real.sin (143/512) ∧ Real.sin (143/512) ≤ (2756798383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp175 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 19 32 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 18 32 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt177 : ((-385280547/2000000000) ≤ Real.cos (1807/1024) ∧ Real.cos (1807/1024) ≤ (-963201367/5000000000)) ∧ ((1226586807/1250000000) ≤ Real.sin (1807/1024) ∧ Real.sin (1807/1024) ≤ (9812694457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp178 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (19/32) 19 32 (3360589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 18 32 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt180 : ((-4999564901/5000000000) ≤ Real.cos (6461/2048) ∧ Real.cos (6461/2048) ≤ (-9999129801/10000000000)) ∧ ((-329803/25000000) ≤ Real.sin (6461/2048) ∧ Real.sin (6461/2048) ≤ (-131921199/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp181 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (19/32) 19 32 (404281/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((16:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 16 (by norm_num) (9/16) 18 32 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt183 : ((-1248778943/5000000000) ≤ Real.cos (4567/1024) ∧ Real.cos (4567/1024) ≤ (-499511577/2000000000)) ∧ ((-9683088589/10000000000) ≤ Real.sin (4567/1024) ∧ Real.sin (4567/1024) ≤ (-2420772147/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp184 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (19/32) 19 32 (3119899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((17:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3408731/16777216) :=
  rpow_hi 17 (by norm_num) (9/16) 18 32 (3408731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt186 : ((1659354171/2000000000) ≤ Real.cos (11655/2048) ∧ Real.cos (11655/2048) ≤ (1037096357/1250000000)) ∧ ((-111648723/200000000) ≤ Real.sin (11655/2048) ∧ Real.sin (11655/2048) ≤ (-5582436149/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp187 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (19/32) 19 32 (3015793/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((18:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1650439/8388608) :=
  rpow_hi 18 (by norm_num) (9/16) 18 32 (1650439/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt189 : ((-720617099/1000000000) ≤ Real.cos (4865/2048) ∧ Real.cos (4865/2048) ≤ (-7206170989/10000000000)) ∧ ((1733333127/2500000000) ≤ Real.sin (4865/2048) ∧ Real.sin (4865/2048) ≤ (6933332509/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt190 : ((1203265661/10000000000) ≤ Real.cos (4949/1024) ∧ Real.cos (4949/1024) ≤ (601632831/5000000000)) ∧ ((-9927343641/10000000000) ≤ Real.sin (4949/1024) ∧ Real.sin (4949/1024) ≤ (-248183591/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt191 : ((195329599/5000000000) ≤ Real.cos (9731/2048) ∧ Real.cos (9731/2048) ≤ (390659199/10000000000)) ∧ ((-2498091589/2500000000) ≤ Real.sin (9731/2048) ∧ Real.sin (9731/2048) ≤ (-1998473271/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt192 : ((-619167079/625000000) ≤ Real.cos (3357/1024) ∧ Real.cos (3357/1024) ≤ (-9906673263/10000000000)) ∧ ((-1363020489/10000000000) ≤ Real.sin (3357/1024) ∧ Real.sin (3357/1024) ≤ (-170377561/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt193 : ((1504001489/2500000000) ≤ Real.cos (1895/2048) ∧ Real.cos (1895/2048) ≤ (6016005957/10000000000)) ∧ ((1996992619/2500000000) ≤ Real.sin (1895/2048) ∧ Real.sin (1895/2048) ≤ (7987970477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt194 : ((-894796061/2000000000) ≤ Real.cos (8701/2048) ∧ Real.cos (8701/2048) ≤ (-279623769/625000000)) ∧ ((-4471674749/5000000000) ≤ Real.sin (8701/2048) ∧ Real.sin (8701/2048) ≤ (-8943349497/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt195 : ((265866291/400000000) ≤ Real.cos (27/32) ∧ Real.cos (27/32) ≤ (1661664319/2500000000)) ∧ ((7471408639/10000000000) ≤ Real.sin (27/32) ∧ Real.sin (27/32) ≤ (2918519/3906250)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt196 : ((-2427618229/2500000000) ≤ Real.cos (433/128) ∧ Real.cos (433/128) ≤ (-1942094583/2000000000)) ∧ ((-95554933/400000000) ≤ Real.sin (433/128) ∧ Real.sin (433/128) ≤ (-597218331/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt197 : ((8083945573/10000000000) ≤ Real.cos (11579/2048) ∧ Real.cos (11579/2048) ≤ (4041972787/5000000000)) ∧ ((-5886410109/10000000000) ≤ Real.sin (11579/2048) ∧ Real.sin (11579/2048) ≤ (-1471602527/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt198 : ((1449904871/10000000000) ≤ Real.cos (2919/2048) ∧ Real.cos (2919/2048) ≤ (181238109/1250000000)) ∧ ((989433049/1000000000) ≤ Real.sin (2919/2048) ∧ Real.sin (2919/2048) ≤ (9894330491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt199 : ((-1234098389/1250000000) ≤ Real.cos (6761/2048) ∧ Real.cos (6761/2048) ≤ (-9872787111/10000000000)) ∧ ((-49687251/312500000) ≤ Real.sin (6761/2048) ∧ Real.sin (6761/2048) ≤ (-1589992031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt200 : ((1544223963/5000000000) ≤ Real.cos (5147/1024) ∧ Real.cos (5147/1024) ≤ (3088447927/10000000000)) ∧ ((-2377781127/2500000000) ≤ Real.sin (5147/1024) ∧ Real.sin (5147/1024) ≤ (-9511124507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt201 : ((9424807847/10000000000) ≤ Real.cos (349/1024) ∧ Real.cos (349/1024) ≤ (1178100981/1250000000)) ∧ ((835650833/2500000000) ≤ Real.sin (349/1024) ∧ Real.sin (349/1024) ≤ (3342603333/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt202 : ((-2544980943/10000000000) ≤ Real.cos (117/64) ∧ Real.cos (117/64) ≤ (-1272490471/5000000000)) ∧ ((4835366377/5000000000) ≤ Real.sin (117/64) ∧ Real.sin (117/64) ≤ (1934146551/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt203 : ((-398794837/400000000) ≤ Real.cos (6593/2048) ∧ Real.cos (6593/2048) ≤ (-2492467731/2500000000)) ∧ ((-775676323/10000000000) ≤ Real.sin (6593/2048) ∧ Real.sin (6593/2048) ≤ (-387838161/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp204 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 20 32 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 19 32 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 20 32 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 19 32 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 20 32 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 19 32 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 20 32 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 19 32 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 20 32 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 19 32 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 20 32 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 19 32 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 20 32 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 19 32 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 20 32 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 19 32 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 20 32 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 19 32 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 20 32 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 19 32 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 20 32 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 19 32 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 15 (by norm_num) (5/8) 20 32 (3087895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (((15:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1680297/8388608) :=
  rpow_hi 15 (by norm_num) (19/32) 19 32 (1680297/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (1015959/47104) ≤ t) (h4 : t ≤ (2034117/94208)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1015959/47104) ≤ t ∧ t ≤ (2034117/94208) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (352104558206777652213/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (704971231740430986789/47104000000000000000) := imul_nn (352104558206777652213/23552000000000000000) (704971231740430986789/47104000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2499071/1048576) (2516481/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2449/1024) (8705/1048576) (by norm_num) hx2
  have hc2r : (-3686768359/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-290404399/400000000) := cos_encl2 _ (2449/1024) (isub (-3686768359/5000000000) (-290404399/400000000) (imul_py (-914618677/1250000000) (-7316697277/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-28293651/5000000000) (28293651/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (844418019/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (687706579/1000000000) := sin_encl2 _ (2449/1024) (iadd (844418019/1250000000) (687706579/1000000000) (imul_nn (6816087527/10000000000) (1363264483/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-485947/80000000) (485947/80000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3686768359/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-290404399/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (844418019/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (687706579/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5157715279/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1255916971/2500000000) := imul_px (-5157715279/10000000000) (-1255916971/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (2337196377/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (601304853/1250000000) := imul_nn (2337196377/5000000000) (601304853/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (4842284721/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1244083029/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2337196377/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (601304853/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (558072521091008746851/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2234705932790518238883/94208000000000000000) := imul_nn (558072521091008746851/23552000000000000000) (2234705932790518238883/94208000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5080739/1048576) (5108061/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4975/1024) (13661/1048576) (by norm_num) hx3
  have hc3r : (165736691/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (49493981/312500000) := cos_encl2 _ (4975/1024) (isub (165736691/1250000000) (49493981/312500000) (imul_nn (1454788723/10000000000) (1454912197/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-25779039/2000000000) (25779039/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2478137559/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2468450247/2500000000) := sin_encl2 _ (4975/1024) (iadd (-2478137559/2500000000) (-2468450247/2500000000) (imul_py (-9893595429/10000000000) (-1978551159/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-18954807/10000000000) (18954807/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (165736691/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (49493981/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2478137559/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2468450247/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (369834891/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (224712301/2500000000) := imul_nn (369834891/5000000000) (224712301/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-703201659/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2754124699/5000000000) := imul_px (-703201659/1250000000) (-2754124699/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (5581954503/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (146879533/250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-475610259/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-348905287/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (704209116414027725361/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (140994246347995882563/4710400000000000000) := imul_nn (704209116414027725361/23552000000000000000) (140994246347995882563/4710400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2499511/524288) (2516553/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (9797/2048) (8521/524288) (by norm_num) hx4
  have hc4r : (34388371/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (17490649/200000000) := cos_encl2 _ (9797/2048) (isub (34388371/625000000) (17490649/200000000) (imul_nn (712326147/10000000000) (712420239/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-162112211/10000000000) (162112211/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2496542303/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9961694599/10000000000) := sin_encl2 _ (9797/2048) (iadd (-2496542303/2500000000) (-9961694599/10000000000) (imul_py (-9974590589/10000000000) (-4986636611/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-11578623/10000000000) (11578623/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (34388371/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (17490649/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2496542303/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9961694599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (263443251/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (213948323/5000000000) := imul_nn (263443251/10000000000) (213948323/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-488609463/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-953934841/2000000000) := imul_px (-488609463/1000000000) (-953934841/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2922698877/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3151538983/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1459328787/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5467484779/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (1635122932077687912153/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (327378501812852455383/9420800000000000000) := imul_nn (1635122932077687912153/47104000000000000000) (327378501812852455383/9420800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (864317/262144) (874179/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6791/2048) (4931/262144) (by norm_num) hx5
  have hc5r : (-1976212613/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9814070273/10000000000) := cos_encl2 _ (6791/2048) (isub (-1976212613/2000000000) (-9814070273/10000000000) (imul_py (-9848437829/10000000000) (-9846695509/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-8156309/2500000000) (8156309/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1919688977/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1548878537/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1919688977/10000000000) (-1548878537/10000000000) (imul_py (-86721859/500000000) (-867065167/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-185251797/10000000000) (185251797/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1976212613/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9814070273/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1919688977/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1548878537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4309207639/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4173699481/10000000000) := imul_px (-4309207639/10000000000) (-4173699481/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-26162223/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-329351297/5000000000) := imul_px (-26162223/312500000) (-329351297/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (307238023/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (425875697/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1668626571/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-6126187373/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (1820354158596516624039/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (728929679253914783313/18841600000000000000) := imul_nn (1820354158596516624039/47104000000000000000) (728929679253914783313/18841600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (496139/524288) (518133/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1981/2048) (10997/524288) (by norm_num) hx6
  have hc6r : (2750711093/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2924033489/5000000000) := cos_encl2 _ (1981/2048) (isub (2750711093/5000000000) (2924033489/5000000000) (imul_nn (2837060177/5000000000) (567536881/1000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-21587271/1250000000) (21587271/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (811262707/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8352521257/10000000000) := sin_encl2 _ (1981/2048) (iadd (811262707/1000000000) (8352521257/10000000000) (imul_nn (2057917143/2500000000) (1646695951/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-59520751/5000000000) (59520751/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2750711093/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2924033489/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (811262707/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8352521257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1061822623/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1160775633/5000000000) := imul_nn (1061822623/5000000000) (1160775633/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (313161603/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1657881687/5000000000) := imul_nn (313161603/1000000000) (1657881687/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (3659835361/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4450929751/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1771445127/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2810423999/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (1976964929123137834461/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (989552228666939627967/23552000000000000000) := imul_nn (1976964929123137834461/47104000000000000000) (989552228666939627967/23552000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2239285/524288) (2263243/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4397/1024) (11979/524288) (by norm_num) hx7
  have hc7r : (-1068039347/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-770711959/2000000000) := cos_encl2 _ (4397/1024) (isub (-1068039347/2500000000) (-770711959/2000000000) (imul_py (-2031694451/5000000000) (-4062328281/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-104384243/5000000000) (104384243/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1846013057/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9041998629/10000000000) := sin_encl2 _ (4397/1024) (iadd (-1846013057/2000000000) (-9041998629/10000000000) (imul_py (-182744489/200000000) (-1141854933/1250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-18568167/2000000000) (18568167/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1068039347/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-770711959/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1846013057/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9041998629/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-313273571/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1370577371/10000000000) := imul_px (-313273571/2000000000) (-1370577371/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-169208157/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-803981213/2500000000) := imul_px (-169208157/500000000) (-803981213/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1046733753/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (154017619/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-3463526697/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-6026348851/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (2112627349242554581059/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (4229827390438975363059/94208000000000000000) := imul_nn (2112627349242554581059/47104000000000000000) (4229827390438975363059/94208000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (909801/1048576) (961047/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1827/2048) (25623/1048576) (by norm_num) hx8
  have hc8r : (3042893197/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6468073187/10000000000) := cos_encl2 _ (1827/2048) (isub (3042893197/5000000000) (6468073187/10000000000) (imul_nn (6275992633/10000000000) (1569466737/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-190206239/10000000000) (190206239/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3814062173/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7937260163/10000000000) := sin_encl2 _ (1827/2048) (iadd (3814062173/5000000000) (7937260163/10000000000) (imul_nn (1945382571/2500000000) (311354169/400000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-76702969/5000000000) (76702969/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (3042893197/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (6468073187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3814062173/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7937260163/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (2016275929/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2213702993/10000000000) := imul_nn (2016275929/10000000000) (2213702993/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (505453281/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1358266679/5000000000) := imul_nn (505453281/2000000000) (1358266679/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (821948687/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5294055373/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4399786989/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-3309815493/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (558072521091244449339/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (4469411865579232215987/94208000000000000000) := imul_nn (558072521091244449339/11776000000000000000) (4469411865579232215987/94208000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (893483/262144) (906965/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (7033/2048) (6741/262144) (by norm_num) hx9
  have hc9r : (-9649436079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2374494837/2500000000) := cos_encl2 _ (7033/2048) (isub (-9649436079/10000000000) (-2374494837/2500000000) (imul_py (-9575290641/10000000000) (-4786062393/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-37072719/5000000000) (37072719/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3129595071/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2636186959/10000000000) := sin_encl2 _ (7033/2048) (iadd (-3129595071/10000000000) (-2636186959/10000000000) (imul_py (-720841919/2500000000) (-1441207177/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-49245479/2000000000) (49245479/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9649436079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2374494837/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3129595071/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2636186959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1553963669/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-738974833/2500000000) := imul_px (-1553963669/5000000000) (-738974833/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-100799197/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-102552119/1250000000) := imul_px (-100799197/1000000000) (-102552119/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (1001816097/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2338156041/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5407778959/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-826046489/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (233933204849218704249/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (101820162643643136951/2048000000000000000) := imul_nn (233933204849218704249/4710400000000000000) (101820162643643136951/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (186137/32768) (187911/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (11689/2048) (887/32768) (by norm_num) hx10
  have hc10r : (4118932447/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8535662789/10000000000) := cos_encl2 _ (11689/2048) (isub (4118932447/5000000000) (8535662789/10000000000) (imul_nn (8385227239/10000000000) (2097075111/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-29472469/2000000000) (29472469/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-5670997517/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5214875683/10000000000) := sin_encl2 _ (11689/2048) (iadd (-5670997517/10000000000) (-5214875683/10000000000) (imul_py (-2721966921/5000000000) (-2720969679/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-9082547/400000000) (9082547/400000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4118932447/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8535662789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-5670997517/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-5214875683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2424177443/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (650957249/2500000000) := imul_nn (2424177443/10000000000) (650957249/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-432488611/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-1534594723/10000000000) := imul_px (-432488611/2500000000) (-1534594723/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (171299677/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4941985037/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7137733403/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-177025849/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (1218081641728004124603/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (4877599538620618455771/94208000000000000000) := imul_nn (1218081641728004124603/23552000000000000000) (4877599538620618455771/94208000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (190491/131072) (197861/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (1517/1024) (3685/131072) (by norm_num) hx11
  have hc11r : (611947391/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1172343381/10000000000) := cos_encl2 _ (1517/1024) (isub (611947391/10000000000) (1172343381/10000000000) (imul_nn (891969059/10000000000) (892321713/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-70005417/2500000000) (70005417/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9931085203/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (199703911/200000000) := sin_encl2 _ (1517/1024) (iadd (9931085203/10000000000) (199703911/200000000) (imul_nn (9956172221/10000000000) (2490027133/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-12543509/5000000000) (12543509/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (611947391/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1172343381/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9931085203/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (199703911/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (171188263/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (340476363/10000000000) := imul_nn (171188263/10000000000) (340476363/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (694538967/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (579987589/2000000000) := imul_nn (694538967/2500000000) (579987589/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (3597181803/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (26412307/50000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-871915507/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2764889223/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (2524563275011014738417/47104000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (5054590859748633662481/94208000000000000000) := imul_nn (2524563275011014738417/47104000000000000000) (5054590859748633662481/94208000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3491469/1048576) (3552627/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6879/2048) (30579/1048576) (by norm_num) hx12
  have hc12r : (-9827714593/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9697820989/10000000000) := cos_encl2 _ (6879/2048) (isub (-9827714593/10000000000) (-9697820989/10000000000) (imul_py (-976484391/1000000000) (-1220086459/1250000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-62870683/10000000000) (62870683/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2440647477/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1870198041/10000000000) := sin_encl2 _ (6879/2048) (iadd (-2440647477/10000000000) (-1870198041/10000000000) (imul_py (-17247049/80000000) (-2154964393/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-17797897/625000000) (17797897/625000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9827714593/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9697820989/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2440647477/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1870198041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2728977163/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1295176249/5000000000) := imul_px (-2728977163/10000000000) (-1295176249/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-677723307/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-499542337/10000000000) := imul_px (-677723307/10000000000) (-499542337/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (5426279/62500000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1346054451/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-2518650421/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-81610789/250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (2605883384256312699441/47104000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (521740709215340572431/9420800000000000000) := imul_nn (2605883384256312699441/47104000000000000000) (521740709215340572431/9420800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5302045/1048576) (5364963/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (10417/2048) (31459/1048576) (by norm_num) hx13
  have hc13r : (3372843313/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3933034217/10000000000) := cos_encl2 _ (10417/2048) (isub (3372843313/10000000000) (3933034217/10000000000) (imul_nn (1826058289/5000000000) (456720119/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-55854653/2000000000) (55854653/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9418218659/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1838958337/2000000000) := sin_encl2 _ (10417/2048) (iadd (-9418218659/10000000000) (-1838958337/2000000000) (imul_py (-9308599837/10000000000) (-9304410507/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_px (-54809411/5000000000) (54809411/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (3372843313/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3933034217/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9418218659/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1838958337/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (863402997/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (1047974971/10000000000) := imul_nn (863402997/10000000000) (1047974971/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1254763737/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2353744293/10000000000) := imul_px (-1254763737/5000000000) (-2353744293/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (1731607637/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (3740083873/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1886707079/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-5618175853/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (33514675569220436661/588800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (671018922268352282223/11776000000000000000) := imul_nn (33514675569220436661/588800000000000000) (671018922268352282223/11776000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (48685/131072) (56787/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (103/256) (4051/131072) (by norm_num) hx14
  have hc14r : (2269009951/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (1165310099/1250000000) := cos_encl2 _ (103/256) (isub (2269009951/2500000000) (1165310099/1250000000) (imul_nn (9197062937/10000000000) (9201457659/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-121023133/10000000000) (121023133/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (3629503379/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2100073279/5000000000) := sin_encl2 _ (103/256) (iadd (3629503379/10000000000) (2100073279/5000000000) (imul_nn (1956944931/5000000000) (156630403/400000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-284386483/10000000000) (284386483/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2269009951/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1165310099/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (3629503379/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2100073279/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1116826211/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (2390889647/10000000000) := imul_nn (1116826211/5000000000) (2390889647/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (223309097/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (269297603/2500000000) := imul_nn (223309097/2500000000) (269297603/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (3965260059/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (76637169/125000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-831698991/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-4540985441/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (2751267974260646183889/47104000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (21517542777020478903/368000000000000000) := imul_nn (2751267974260646183889/47104000000000000000) (21517542777020478903/368000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (121851/65536) (126021/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (3873/2048) (2085/65536) (by norm_num) hx15
  have hc15r : (-1725318787/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1422558559/5000000000) := cos_encl2 _ (3873/2048) (isub (-1725318787/5000000000) (-1422558559/5000000000) (imul_py (-3148674093/10000000000) (-3147080599/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-301963481/10000000000) (301963481/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (4693189761/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9591530401/10000000000) := sin_encl2 _ (3873/2048) (iadd (4693189761/5000000000) (9591530401/10000000000) (imul_nn (9486553251/10000000000) (9268903/9765625) pt39.2 hd15.1 (by norm_num)) (imul_nx (-100173729/10000000000) (100173729/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-1725318787/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1422558559/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (4693189761/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (9591530401/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-854038773/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-4218727/62500000) := imul_px (-854038773/10000000000) (-4218727/62500000) hp15 hc15 (by norm_num)
  have hi15 : (2226893087/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2373920377/10000000000) := imul_nn (2226893087/10000000000) (2373920377/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1555610643/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (13639943/25000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-4426698841/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-270883133/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (1408418232828525839739/23552000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1409942463479509285773/23552000000000000000) := imul_nn (1408418232828525839739/23552000000000000000) (1409942463479509285773/23552000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (1704823/524288) (1738889/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (3363/1024) (17033/524288) (by norm_num) hx16
  have hc16r : (-1988936697/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9847126367/10000000000) := cos_encl2 _ (3363/1024) (isub (-1988936697/2000000000) (-9847126367/10000000000) (imul_py (-9898516803/10000000000) (-9893293049/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-23083341/5000000000) (23083341/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-108914087/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-549356011/5000000000) := sin_encl2 _ (3363/1024) (iadd (-108914087/625000000) (-549356011/5000000000) (imul_py (-177630459/1250000000) (-710146871/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-8039543/250000000) (8039543/250000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-1988936697/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9847126367/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-108914087/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-549356011/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-2380767001/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-282182759/1250000000) := imul_px (-2380767001/10000000000) (-282182759/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (-52148279/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-251880663/10000000000) := imul_px (-52148279/1250000000) (-251880663/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (146090857/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (399814391/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-4843885073/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-2418945727/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-774640383/5000000000) (-171200223/5000000000) hM hS16 (by norm_num)
  have e2 := imul_px (-26147007083/2500000000) (-6521605601/1250000000) hT hI16 (by norm_num)
  have e3 := icmul (-2380767001/625000000) (-282182759/78125000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (-72114790557/5000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (-44317319203/5000000000) := iadd (-72114790557/5000000000) (-44317319203/5000000000) (iadd (-53068654549/5000000000) (-26257622627/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15754747047/10000000000) (69061587091/10000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (1133880809/10000000000) (2346256833/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (-52148279/78125000) (-251880663/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (8719290411/5000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (37301342997/5000000000) := isub (8719290411/5000000000) (37301342997/5000000000) (isub (6704245107/5000000000) (33963853141/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (529092673/5000000000) (1153184017/10000000000) hM hr16 (by norm_num)
  have u2 := imul_px (-1125973387/1250000000) (-5432668701/10000000000) hT hi16 (by norm_num)
  have hY := iadd (-31798407/40000000) (-1069871171/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-51404961679/10000000000) (-48689897019/10000000000) hT hr16 (by norm_num)
  have v2 := imul_nx (5903453/500000000) (101037291/5000000000) hM hi16 (by norm_num)
  have hYI := isub (-51607036261/10000000000) (-48807966079/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2332308206771/5000000000) (-2327192863401/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6740132207/10000000000) (2698970629/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (1050709924671/10000000000) (1110536482969/10000000000) hw hr16 (by norm_num)
  have g2 := imul_px (-281493347/5000000000) (-10610681/625000000) hwi hi16 (by norm_num)
  have hZ := iadd (1050146937977/10000000000) (1110366712073/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1606405053/5000000000) (-1521559281/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_nx (7327186017/625000000) (19460137453/1000000000) hw hi16 (by norm_num)
  have hZI := isub (-49453546159/2500000000) (-118756535553/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-136620323471/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (-19719169393/2500000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (40812281649/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (99787680503/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (19719169393/2500000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_neg (d := (19719169393/2500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (40812281649/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (33/64) (17/32) (2034117/94208) (2008241/8388608) (19719169393/2500000000) (40812281649/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (2034117/94208) ≤ t) (h4 : t ≤ (509079/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2034117/94208) ≤ t ∧ t ≤ (509079/23552) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp46 rp47 h1 h2
  have hx2r : (704971231738579940319/47104000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (176433336766364405943/11776000000000000000) := imul_nn (704971231738579940319/47104000000000000000) (176433336766364405943/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (629119/262144) (633473/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1233/512) (2177/262144) (by norm_num) hx2
  have hc2r : (-7484687791/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7373251077/10000000000) := cos_encl2 _ (1233/512) (isub (-7484687791/10000000000) (-7373251077/10000000000) (imul_py (-1857274381/2500000000) (-58037823/78125000) pt45.1 hd2.1 (by norm_num)) (imul_px (-55590267/10000000000) (55590267/10000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (6631989411/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1688902887/2500000000) := sin_encl2 _ (1233/512) (iadd (6631989411/10000000000) (1688902887/2500000000) (imul_nn (1338737013/2000000000) (3346957947/5000000000) pt45.2 hd2.1 (by norm_num)) (imul_nx (-30847827/5000000000) (30847827/5000000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7484687791/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7373251077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (6631989411/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1688902887/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-264623737/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1275489103/2500000000) := imul_px (-264623737/500000000) (-1275489103/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (91780737/200000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4776939863/10000000000) := imul_nn (91780737/200000000) (4776939863/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (235376263/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1224510897/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (91780737/200000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4776939863/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp49 rp50 h1 h2
  have hx3r : (1117352966393407055913/47104000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (559280445303325341921/23552000000000000000) := imul_nn (1117352966393407055913/47104000000000000000) (559280445303325341921/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2554027/524288) (2567509/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (10003/2048) (6741/524288) (by norm_num) hx3
  have hc3r : (316722173/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (73484461/400000000) := cos_encl2 _ (10003/2048) (isub (316722173/2000000000) (73484461/400000000) (imul_nn (342058101/2000000000) (342086377/2000000000) pt48.1 hd3.1 (by norm_num)) (imul_nx (-3166991/250000000) (3166991/250000000) pt48.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2468656773/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9829829161/10000000000) := sin_encl2 _ (10003/2048) (iadd (-2468656773/2500000000) (-9829829161/10000000000) (imul_py (-9852635321/10000000000) (-2462955233/2500000000) pt48.2 hd3.1 (by norm_num)) (imul_px (-21991771/10000000000) (21991771/10000000000) pt48.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (316722173/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (73484461/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2468656773/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9829829161/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (883441301/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1060657143/10000000000) := imul_nn (883441301/10000000000) (1060657143/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2850560137/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-685464881/1250000000) := imul_px (-2850560137/5000000000) (-685464881/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (5590966561/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5958700731/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-34752607/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-141355837/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp52 rp53 h1 h2
  have hx4r : (1409942463478105745043/47104000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (35286667353250278081/1177600000000000000) := imul_nn (1409942463478105745043/47104000000000000000) (35286667353250278081/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5032819/1048576) (5066893/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9863/2048) (17037/1048576) (by norm_num) hx4
  have hc4r : (174339503/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1195048993/10000000000) := cos_encl2 _ (9863/2048) (isub (174339503/2000000000) (1195048993/10000000000) (imul_nn (1033305049/10000000000) (1033441459/10000000000) pt51.1 hd4.1 (by norm_num)) (imul_nx (-80803767/5000000000) (80803767/5000000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-9963247691/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4964176307/5000000000) := sin_encl2 _ (9863/2048) (iadd (-9963247691/10000000000) (-4964176307/5000000000) (imul_py (-9946456593/10000000000) (-310785741/312500000) pt51.2 hd4.1 (by norm_num)) (imul_px (-8395549/5000000000) (8395549/5000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (174339503/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1195048993/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-9963247691/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4964176307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (104342517/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (597524639/10000000000) := imul_nn (104342517/2500000000) (597524639/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2490812517/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4753710013/10000000000) := imul_px (-2490812517/5000000000) (-4753710013/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (6008336629/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (655622537/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3046854229/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2730244599/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp55 rp56 h1 h2
  have hx5r : (3273785018124816358539/94208000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (81933104302449227421/2355200000000000000) := imul_nn (3273785018124816358539/94208000000000000000) (81933104302449227421/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (874165/262144) (884043/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (1717/512) (4939/262144) (by norm_num) hx5
  have hc5r : (-4907956103/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9734917509/10000000000) := cos_encl2 _ (1717/512) (isub (-4907956103/5000000000) (-9734917509/10000000000) (imul_py (-9776282443/10000000000) (-1221818409/1250000000) pt54.1 hd5.1 (by norm_num)) (imul_nx (-39629763/10000000000) (39629763/10000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2287595271/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-76753447/400000000) := sin_encl2 _ (1717/512) (iadd (-2287595271/10000000000) (-76753447/400000000) (imul_py (-525850597/2500000000) (-1051514529/5000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-184192883/10000000000) (184192883/10000000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4907956103/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9734917509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2287595271/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-76753447/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2194905547/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2070018811/5000000000) := imul_px (-2194905547/5000000000) (-2070018811/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1023044103/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-81603711/1000000000) := imul_px (-1023044103/10000000000) (-81603711/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (323705107/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (604046937/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-7116752561/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1569131577/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp58 rp59 h1 h2
  have hx6r : (3644648396265863687157/94208000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (182429423767120418331/4710400000000000000) := imul_nn (3644648396265863687157/94208000000000000000) (182429423767120418331/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1036133/1048576) (1080475/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2067/2048) (22171/1048576) (by norm_num) hx6
  have hc6r : (257228159/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1100739517/2000000000) := cos_encl2 _ (2067/2048) (isub (257228159/500000000) (1100739517/2000000000) (imul_nn (5323535257/10000000000) (1331181377/2500000000) pt57.1 hd6.1 (by norm_num)) (imul_px (-178972077/10000000000) (178972077/10000000000) pt57.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8349995089/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4288529123/5000000000) := sin_encl2 _ (2067/2048) (iadd (8349995089/10000000000) (4288529123/5000000000) (imul_nn (528911289/625000000) (8464472711/10000000000) pt57.2 hd6.1 (by norm_num)) (imul_px (-22517107/2000000000) (22517107/2000000000) pt57.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (257228159/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1100739517/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8349995089/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4288529123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (62059107/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2246875869/10000000000) := imul_nn (62059107/312500000) (2246875869/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (40290553/125000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3501570517/10000000000) := imul_nn (40290553/125000000) (3501570517/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3604416959/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4663063617/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3893508321/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2774955791/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp61 rp62 h1 h2
  have hx7r : (3958208914664046248343/94208000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (247655498192845819029/5888000000000000000) := imul_nn (3958208914664046248343/94208000000000000000) (247655498192845819029/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4526197/1048576) (4574091/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (8887/2048) (23947/1048576) (by norm_num) hx7
  have hc7r : (-77141799/200000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-686159891/2000000000) := cos_encl2 _ (8887/2048) (isub (-77141799/200000000) (-686159891/2000000000) (imul_py (-3644419897/10000000000) (-910867377/2500000000) pt60.1 hd7.1 (by norm_num)) (imul_nx (-212670053/10000000000) (212670053/10000000000) pt60.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-2348872719/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4613301271/5000000000) := sin_encl2 _ (8887/2048) (iadd (-2348872719/2500000000) (-4613301271/5000000000) (imul_py (-931226093/1000000000) (-1163729061/1250000000) pt60.2 hd7.1 (by norm_num)) (imul_nx (-41614973/5000000000) (41614973/5000000000) pt60.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-77141799/200000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-686159891/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-2348872719/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4613301271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-728921761/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-610108101/5000000000) := imul_px (-728921761/5000000000) (-610108101/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-35511631/100000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-820395513/2500000000) := imul_px (-35511631/100000000) (-820395513/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2146573437/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (688569483/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7444671421/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-6056537843/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp64 rp65 h1 h2
  have hx8r : (4229827390435261065417/94208000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1058600020597282820433/23552000000000000000) := imul_nn (4229827390435261065417/94208000000000000000) (1058600020597282820433/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (961031/1048576) (1012217/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1927/2048) (25593/1048576) (by norm_num) hx8
  have hc8r : (5691474209/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3043850263/5000000000) := cos_encl2 _ (1927/2048) (isub (5691474209/10000000000) (3043850263/5000000000) (imul_nn (5888710099/10000000000) (1472616159/2500000000) pt63.1 hd8.1 (by norm_num)) (imul_px (-19723589/1000000000) (19723589/1000000000) pt63.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3967406907/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (205619063/250000000) := sin_encl2 _ (1927/2048) (iadd (3967406907/5000000000) (205619063/250000000) (imul_nn (8078584663/10000000000) (8080991671/10000000000) pt63.2 hd8.1 (by norm_num)) (imul_px (-143770849/10000000000) (143770849/10000000000) pt63.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (5691474209/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (3043850263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3967406907/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (205619063/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (377127349/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2152328033/10000000000) := imul_nn (377127349/2000000000) (2152328033/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (20538089/78125000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (726973463/2500000000) := imul_nn (20538089/78125000) (726973463/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (2016105091/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (699396931/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4815796029/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-3148643991/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp67 rp68 h1 h2
  have hx9r : (1117352966393878971057/23552000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1118560890606199130769/23552000000000000000) := imul_nn (1117352966393878971057/23552000000000000000) (1118560890606199130769/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1813855/524288) (1840801/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (3569/1024) (13473/524288) (by norm_num) hx9
  have hc9r : (-9501553197/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2331306833/2500000000) := cos_encl2 _ (3569/1024) (isub (-9501553197/10000000000) (-2331306833/2500000000) (imul_py (-9414944607/10000000000) (-4705917961/5000000000) pt66.1 hd9.1 (by norm_num)) (imul_nx (-8660859/1000000000) (8660859/1000000000) pt66.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3612227067/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1563614623/5000000000) := sin_encl2 _ (3569/1024) (iadd (-3612227067/10000000000) (-1563614623/5000000000) (imul_py (-421285571/1250000000) (-673834349/2000000000) pt66.2 hd9.1 (by norm_num)) (imul_nx (-241942499/10000000000) (241942499/10000000000) pt66.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9501553197/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2331306833/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3612227067/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1563614623/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-316718591/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1451068287/5000000000) := imul_px (-316718591/1000000000) (-1451068287/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-150509533/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-486617969/5000000000) := imul_px (-150509533/1250000000) (-486617969/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (54064017/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1346519437/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-6019872293/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-4121879929/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp70 rp71 h1 h2
  have hx10r : (468372748160386593387/9420800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (25482559055581957437/512000000000000000) := imul_nn (468372748160386593387/9420800000000000000) (25482559055581957437/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (3006333/524288) (3034755/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (11799/2048) (14211/524288) (by norm_num) hx10
  have hc10r : (8530137083/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2200900649/2500000000) := cos_encl2 _ (11799/2048) (isub (8530137083/10000000000) (2200900649/2500000000) (imul_nn (8665277661/10000000000) (4334231009/5000000000) pt69.1 hd10.1 (by norm_num)) (imul_nx (-67570289/5000000000) (67570289/5000000000) pt69.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-5220717873/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1187240821/2500000000) := sin_encl2 _ (11799/2048) (iadd (-5220717873/10000000000) (-1187240821/2500000000) (imul_py (-4985756337/10000000000) (-249196241/500000000) pt69.2 hd10.1 (by norm_num)) (imul_px (-1835637/78125000) (1835637/78125000) pt69.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8530137083/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2200900649/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-5220717873/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1187240821/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2510185123/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (22271559/80000000) := imul_nn (2510185123/10000000000) (22271559/80000000) hp10 hc10 (by norm_num)
  have hi10 : (-1650936717/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-1397489497/10000000000) := imul_px (-1650936717/10000000000) (-1397489497/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (675041879/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5476983749/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-767080901/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2759684713/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp73 rp74 h1 h2
  have hx11r : (2438799769308449027889/47104000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1220718127581376008777/23552000000000000000) := imul_nn (2438799769308449027889/47104000000000000000) (1220718127581376008777/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1582225/1048576) (1641327/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (787/512) (29551/1048576) (by norm_num) hx11
  have hc11r : (55011649/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (123693243/2000000000) := cos_encl2 _ (787/512) (isub (55011649/10000000000) (123693243/2000000000) (imul_nn (42084007/1250000000) (21050363/625000000) pt72.1 hd11.1 (by norm_num)) (imul_px (-281660407/10000000000) (281660407/10000000000) pt72.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9980865729/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000763671/2000000000) := sin_encl2 _ (787/512) (iadd (9980865729/10000000000) (2000763671/2000000000) (imul_nn (9990357601/10000000000) (9994326483/10000000000) pt72.2 hd11.1 (by norm_num)) (imul_px (-296621/312500000) (296621/312500000) pt72.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (55011649/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (123693243/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9980865729/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000763671/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (15389147/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (5827333/312500000) := imul_nn (15389147/10000000000) (5827333/312500000) hp11 hc11 (by norm_num)
  have hi11 : (2792081643/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (3016265943/10000000000) := imul_nn (2792081643/10000000000) (3016265943/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1695299271/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1132691681/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4878727367/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2503103483/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp76 rp77 h1 h2
  have hx12r : (5054590859744911228371/94208000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1265013792367879859547/23552000000000000000) := imul_nn (5054590859744911228371/94208000000000000000) (1265013792367879859547/23552000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3552505/1048576) (3613447/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3499/1024) (30471/1048576) (by norm_num) hx12
  have hc12r : (-9702187959/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-381603259/400000000) := cos_encl2 _ (3499/1024) (isub (-9702187959/10000000000) (-381603259/400000000) (imul_py (-9623166287/10000000000) (-9619103147/10000000000) pt75.1 hd12.1 (by norm_num)) (imul_nx (-9877709/1250000000) (9877709/1250000000) pt75.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-187434869/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2438522669/10000000000) := sin_encl2 _ (3499/1024) (iadd (-187434869/625000000) (-2438522669/10000000000) (imul_py (-42489287/156250000) (-543633241/2000000000) pt75.2 hd12.1 (by norm_num)) (imul_nx (-17477721/625000000) (17477721/625000000) pt75.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9702187959/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-381603259/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-187434869/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2438522669/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-28007821/100000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-101928769/400000000) := imul_px (-28007821/100000000) (-101928769/400000000) hp12 hc12 (by norm_num)
  have hi12 : (-432862549/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-325672813/5000000000) := imul_px (-432862549/5000000000) (-325672813/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (294908221/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (155761959/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-1148890493/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-3154449109/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp79 rp80 h1 h2
  have hx13r : (5217407092149681256083/94208000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (130576185394761640197/2355200000000000000) := imul_nn (5217407092149681256083/94208000000000000000) (130576185394761640197/2355200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2682157/524288) (2713811/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (10539/2048) (15827/524288) (by norm_num) hx13
  have hc13r : (490701823/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4475407551/10000000000) := cos_encl2 _ (10539/2048) (isub (490701823/1250000000) (4475407551/10000000000) (imul_nn (1049888469/2500000000) (4201468259/10000000000) pt78.1 hd13.1 (by norm_num)) (imul_nx (-68484823/2500000000) (68484823/2500000000) pt78.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4600696833/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1788718867/2000000000) := sin_encl2 _ (10539/2048) (iadd (-4600696833/5000000000) (-1788718867/2000000000) (imul_py (-4537280697/5000000000) (-9070426607/10000000000) pt78.2 hd13.1 (by norm_num)) (imul_px (-7927017/625000000) (7927017/625000000) pt78.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (490701823/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (4475407551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4600696833/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1788718867/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (200981017/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (124125539/1000000000) := imul_nn (200981017/2000000000) (124125539/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1276004403/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-457888223/2000000000) := imul_px (-1276004403/5000000000) (-457888223/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (1594721527/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (435649457/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-8296461271/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-340243139/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp82 rp83 h1 h2
  have hx14r : (67101892226788646943/1177600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (167936083287957630501/2944000000000000000) := imul_nn (67101892226788646943/1177600000000000000) (167936083287957630501/2944000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (453911/1048576) (518889/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (475/1024) (32489/1048576) (by norm_num) hx14
  have hc14r : (440018587/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9081914883/10000000000) := cos_encl2 _ (475/1024) (isub (440018587/500000000) (9081914883/10000000000) (imul_nn (8938996913/10000000000) (894328971/1000000000) pt81.1 hd14.1 (by norm_num)) (imul_px (-138625173/10000000000) (138625173/10000000000) pt81.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (4194854023/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2375599017/5000000000) := sin_encl2 _ (475/1024) (iadd (4194854023/10000000000) (2375599017/5000000000) (imul_nn (55899403/125000000) (4474099817/10000000000) pt81.2 hd14.1 (by norm_num)) (imul_px (-277098217/10000000000) (277098217/10000000000) pt81.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (440018587/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (9081914883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (4194854023/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2375599017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (2165809327/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (2427245159/10000000000) := imul_nn (2165809327/10000000000) (2427245159/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (1032371613/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (317452943/2500000000) := imul_nn (1032371613/10000000000) (317452943/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (1880265427/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (6783739729/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3632044829/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1043519613/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp85 rp86 h1 h2
  have hx15r : (5508490950913514062707/94208000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (5385201126278777661/92000000000000000) := imul_nn (5508490950913514062707/94208000000000000000) (5385201126278777661/92000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (504079/262144) (520689/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (4003/2048) (8305/262144) (by norm_num) hx15
  have hc15r : (-4038169881/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-862191237/2500000000) := cos_encl2 _ (4003/2048) (isub (-4038169881/10000000000) (-862191237/2500000000) (imul_py (-3744406971/10000000000) (-1871263929/5000000000) pt84.1 hd15.1 (by norm_num)) (imul_px (-29376291/1000000000) (29376291/1000000000) pt84.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (9149228491/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9391135423/10000000000) := sin_encl2 _ (4003/2048) (iadd (9149228491/10000000000) (9391135423/10000000000) (imul_nn (2316963819/2500000000) (4636254319/5000000000) pt84.2 hd15.1 (by norm_num)) (imul_nx (-23725357/2000000000) (23725357/2000000000) pt84.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-4038169881/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-862191237/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (9149228491/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (9391135423/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-1042651571/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-818210131/10000000000) := imul_px (-1042651571/10000000000) (-818210131/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (135664353/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (484956423/2000000000) := imul_nn (135664353/625000000) (484956423/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (2717879283/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2982764799/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-509346001/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-1749296337/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp88 rp89 h1 h2
  have hx16r : (2819884926957153286257/47104000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (352866673532390274351/5888000000000000000) := imul_nn (2819884926957153286257/47104000000000000000) (352866673532390274351/5888000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (3477203/1048576) (3545389/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (3429/1024) (34093/1048576) (by norm_num) hx16
  have hc16r : (-2463318183/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-303575851/312500000) := cos_encl2 _ (3429/1024) (isub (-2463318183/2500000000) (-303575851/312500000) (imul_py (-489321819/500000000) (-305664487/312500000) pt87.1 hd16.1 (by norm_num)) (imul_nx (-522159/78125000) (522159/78125000) pt87.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-74182319/312500000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1736362743/10000000000) := sin_encl2 _ (3429/1024) (iadd (-74182319/312500000) (-1736362743/10000000000) (imul_py (-2055641749/10000000000) (-1027277601/5000000000) pt87.2 hd16.1 (by norm_num)) (imul_nx (-318192459/10000000000) (318192459/10000000000) pt87.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-2463318183/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-303575851/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-74182319/312500000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1736362743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-1231659679/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2227040683/10000000000) := imul_px (-1231659679/5000000000) (-2227040683/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-118691767/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-398062631/10000000000) := imul_px (-118691767/2000000000) (-398062631/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (10182397/400000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (747697783/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-1137383769/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-268419871/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp91 rp92 h1 h2
  have hx17r : (1440771856942421462823/23552000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1442329415979250010769/23552000000000000000) := imul_nn (1440771856942421462823/23552000000000000000) (1442329415979250010769/23552000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 9 (2425043/524288) (2459949/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (9541/2048) (17453/524288) (by norm_num) hx17
  have hc17r : (-173825493/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102005299/5000000000) := cos_encl2 _ (9541/2048) (isub (-173825493/2000000000) (-102005299/5000000000) (imul_py (-134179431/2500000000) (-536420339/10000000000) pt90.1 hd17.1 (by norm_num)) (imul_nx (-332409741/10000000000) (332409741/10000000000) pt90.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (-1000345309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490546689/2500000000) := sin_encl2 _ (9541/2048) (iadd (-1000345309/1000000000) (-2490546689/2500000000) (imul_py (-9985586317/10000000000) (-9980053529/10000000000) pt90.2 hd17.1 (by norm_num)) (imul_nx (-17866773/10000000000) (17866773/10000000000) pt90.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-173825493/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-102005299/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (-1000345309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2490546689/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-210794499/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-45287301/10000000000) := imul_px (-210794499/10000000000) (-45287301/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-1213097599/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-1105728223/5000000000) := imul_px (-1213097599/5000000000) (-1105728223/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (21882713/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1846600807/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (-8113114043/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (-2179407707/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp94 rp95 h1 h2
  have hx18r : (734919291131819919651/11776000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (73571378206923870387/1177600000000000000) := imul_nn (734919291131819919651/11776000000000000000) (73571378206923870387/1177600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 9 (6143705/1048576) (6214951/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (12069/2048) (35623/1048576) (by norm_num) hx18
  have hc18r : (9114103557/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9377836269/10000000000) := cos_encl2 _ (12069/2048) (isub (9114103557/10000000000) (9377836269/10000000000) (imul_nn (462165067/500000000) (4624319243/5000000000) pt93.1 hd18.1 (by norm_num)) (imul_nx (-129197783/10000000000) (129197783/10000000000) pt93.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (-4117185443/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1743293827/5000000000) := sin_encl2 _ (12069/2048) (iadd (-4117185443/10000000000) (-1743293827/5000000000) (imul_py (-76059677/200000000) (-3800789247/10000000000) pt93.2 hd18.1 (by norm_num)) (imul_px (-314201593/10000000000) (314201593/10000000000) pt93.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (9114103557/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (9377836269/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (-4117185443/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1743293827/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (981341417/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (2210378473/10000000000) := imul_nn (981341417/5000000000) (2210378473/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-121303809/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-750821591/10000000000) := imul_px (-121303809/1250000000) (-750821591/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (100322413/500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (5903580087/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (-1816708903/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (-1021927401/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp97 rp98 h1 h2
  have hx19r : (5989333382983187329383/94208000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (187369006384441030443/2944000000000000000) := imul_nn (5989333382983187329383/94208000000000000000) (187369006384441030443/2944000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 10 (6093/8192) (6659/8192) hx19r (by norm_num)
  have hd19 := dtrig _ (797/1024) (283/8192) (by norm_num) hx19
  have hc19r : (274965911/400000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ≤ (3681739789/5000000000) := cos_encl2 _ (797/1024) (isub (274965911/400000000) (3681739789/5000000000) (imul_nn (711668911/1000000000) (7120938243/10000000000) pt96.1 hd19.1 (by norm_num)) (imul_px (-48508267/2000000000) (48508267/2000000000) pt96.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (1354130907/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ≤ (7266842361/10000000000) := sin_encl2 _ (797/1024) (iadd (1354130907/2000000000) (7266842361/10000000000) (imul_nn (1403330749/2000000000) (7020843151/10000000000) pt96.2 hd19.1 (by norm_num)) (imul_px (-24599921/1000000000) (24599921/1000000000) pt96.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (274965911/400000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (3681739789/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (1354130907/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (7266842361/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (359600839/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (105581203/625000000) := imul_nn (359600839/2500000000) (105581203/625000000) hp19 hc19 (by norm_num)
  have hi19 : (1416747577/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (833564567/5000000000) := imul_nn (1416747577/10000000000) (833564567/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (107651613/312500000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (1518575867/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (-3833398469/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (-3442507871/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp100 rp101 h1 h2
  have hx20r : (6093669945082907372733/94208000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1525064390089048319073/23552000000000000000) := imul_nn (6093669945082907372733/94208000000000000000) (1525064390089048319073/23552000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 10 (60661/32768) (62955/32768) hx20r (by norm_num)
  have hd20 := dtrig _ (3863/2048) (1147/32768) (by norm_num) hx20
  have hc20r : (-3435058667/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1383812617/5000000000) := cos_encl2 _ (3863/2048) (isub (-3435058667/10000000000) (-1383812617/5000000000) (imul_py (-3102292227/10000000000) (-1550195837/5000000000) pt99.1 hd20.1 (by norm_num)) (imul_px (-8319161/250000000) (8319161/250000000) pt99.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (4696101119/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((10:ℕ):ℝ) * (2 * Real.pi)) ≤ (9615209439/10000000000) := sin_encl2 _ (3863/2048) (iadd (4696101119/5000000000) (9615209439/10000000000) (imul_nn (9500793827/10000000000) (190132357/200000000) pt99.2 hd20.1 (by norm_num)) (imul_nx (-108591589/10000000000) (108591589/10000000000) pt99.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3435058667/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1383812617/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (4696101119/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (9615209439/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-192025743/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-563552969/10000000000) := imul_px (-192025743/2500000000) (-563552969/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (382494233/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (5375069/25000000) := imul_nn (382494233/2000000000) (5375069/25000000) hp20 hs20 (by norm_num)
  have hS20 : (669187161/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (3514663183/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (-5754325773/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (-1292480271/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_py (-3514663183/10000000000) (-627362963/5000000000) hM hS20 (by norm_num)
  have e2 := imul_px (-124380367281/10000000000) (-13953465159/5000000000) hT hI20 (by norm_num)
  have e3 := icmul (-192025743/125000000) (-563552969/500000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (-8953568119/625000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (-5054089453/1250000000) := iadd (-8953568119/625000000) (-5054089453/1250000000) (iadd (-1998359851/156250000) (-7290414061/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (57795727767/10000000000) (1899245519/125000000) hT hS20 (by norm_num)
  have f2 := imul_nx (605850127/10000000000) (2877162887/10000000000) hM hI20 (by norm_num)
  have f3 := icmul (382494233/100000000) (5375069/1250000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (148975161/125000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (113084368093/10000000000) := isub (148975161/125000000) (113084368093/10000000000) (isub (686482061/125000000) (151333791393/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (132082727/5000000000) (192025743/5000000000) hM hr20 (by norm_num)
  have u2 := imul_nn (20646814011/5000000000) (23236538311/5000000000) hT hi20 (by norm_num)
  have hY := iadd (10389448369/2500000000) (11714282027/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-664105117/400000000) (-1521012911/1250000000) hT hr20 (by norm_num)
  have v2 := imul_py (-5375069/50000000) (-448235429/5000000000) hM hi20 (by norm_num)
  have hYI := isub (-15706157067/10000000000) (-693318093/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-29217404719/62500000) (-4664386921353/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (6754720937/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (262862909809/10000000000) (359071606381/10000000000) hw hr20 (by norm_num)
  have g2 := imul_nn (0) (2904567289/10000000000) hwi hi20 (by norm_num)
  have hZ := iadd (262862909809/10000000000) (36197617367/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-518832123/5000000000) (0) hwi hr20 (by norm_num)
  have g4 := imul_py (-50254581237/500000000) (-892050548949/10000000000) hw hi20 (by norm_num)
  have hZI := isub (891012884703/10000000000) (50254581237/500000000) g3 g4 (by norm_num)
  have hPR2 : (-82795195917/5000000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (-11940675661/2000000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2117711131/1000000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (125125328397/10000000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11940675661/2000000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_neg (d := (11940675661/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (2117711131/1000000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (1/2) (17/32) (509079/23552) (1875751/8388608) (11940675661/2000000000) (2117711131/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1015959/47104) ≤ t) (h4 : t ≤ (2034117/94208)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1015959/47104) ≤ t ∧ t ≤ (2034117/94208) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp102 rp103 h1 h2
  have hx2r : (352104558206777652213/23552000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (704971231740430986789/47104000000000000000) := imul_nn (352104558206777652213/23552000000000000000) (704971231740430986789/47104000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2499071/1048576) (2516481/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2449/1024) (8705/1048576) (by norm_num) hx2
  have hc2r : (-3686768359/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-290404399/400000000) := cos_encl2 _ (2449/1024) (isub (-3686768359/5000000000) (-290404399/400000000) (imul_py (-914618677/1250000000) (-7316697277/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-28293651/5000000000) (28293651/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (844418019/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (687706579/1000000000) := sin_encl2 _ (2449/1024) (iadd (844418019/1250000000) (687706579/1000000000) (imul_nn (6816087527/10000000000) (1363264483/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-485947/80000000) (485947/80000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3686768359/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-290404399/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (844418019/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (687706579/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5102156261/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4916020841/10000000000) := imul_px (-5102156261/10000000000) (-4916020841/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (457422997/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (190344827/400000000) := imul_nn (457422997/1000000000) (190344827/400000000) hp2 hs2 (by norm_num)
  have hS2 : (4897843739/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5083979159/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (457422997/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (190344827/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp104 rp105 h1 h2
  have hx3r : (558072521091008746851/23552000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2234705932790518238883/94208000000000000000) := imul_nn (558072521091008746851/23552000000000000000) (2234705932790518238883/94208000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5080739/1048576) (5108061/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4975/1024) (13661/1048576) (by norm_num) hx3
  have hc3r : (165736691/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (49493981/312500000) := cos_encl2 _ (4975/1024) (isub (165736691/1250000000) (49493981/312500000) (imul_nn (1454788723/10000000000) (1454912197/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-25779039/2000000000) (25779039/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2478137559/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2468450247/2500000000) := sin_encl2 _ (4975/1024) (iadd (-2478137559/2500000000) (-2468450247/2500000000) (imul_py (-9893595429/10000000000) (-1978551159/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-18954807/10000000000) (18954807/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (165736691/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (49493981/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2478137559/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2468450247/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (357353341/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (883551409/10000000000) := imul_nn (357353341/5000000000) (883551409/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-691233651/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-5322351607/10000000000) := imul_px (-691233651/1250000000) (-5322351607/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (5612550421/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (745941321/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-477819619/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-140932733/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp106 rp107 h1 h2
  have hx4r : (704209116414027725361/23552000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (140994246347995882563/4710400000000000000) := imul_nn (704209116414027725361/23552000000000000000) (140994246347995882563/4710400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (2499511/524288) (2516553/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (9797/2048) (8521/524288) (by norm_num) hx4
  have hc4r : (34388371/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (17490649/200000000) := cos_encl2 _ (9797/2048) (isub (34388371/625000000) (17490649/200000000) (imul_nn (712326147/10000000000) (712420239/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-162112211/10000000000) (162112211/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2496542303/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9961694599/10000000000) := sin_encl2 _ (9797/2048) (iadd (-2496542303/2500000000) (-9961694599/10000000000) (imul_py (-9974590589/10000000000) (-4986636611/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-11578623/10000000000) (11578623/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (34388371/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (17490649/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2496542303/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9961694599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (252274121/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4187277/100000000) := imul_nn (252274121/10000000000) (4187277/100000000) hp4 hc4 (by norm_num)
  have hi4 : (-4781395663/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-913491131/2000000000) := imul_px (-4781395663/10000000000) (-913491131/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2932412271/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1596564567/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5737034901/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5131186587/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp108 rp109 h1 h2
  have hx5r : (1635122932077687912153/47104000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (327378501812852455383/9420800000000000000) := imul_nn (1635122932077687912153/47104000000000000000) (327378501812852455383/9420800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (864317/262144) (874179/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6791/2048) (4931/262144) (by norm_num) hx5
  have hc5r : (-1976212613/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9814070273/10000000000) := cos_encl2 _ (6791/2048) (isub (-1976212613/2000000000) (-9814070273/10000000000) (imul_py (-9848437829/10000000000) (-9846695509/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-8156309/2500000000) (8156309/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1919688977/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1548878537/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1919688977/10000000000) (-1548878537/10000000000) (imul_py (-86721859/500000000) (-867065167/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-185251797/10000000000) (185251797/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1976212613/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9814070273/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1919688977/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1548878537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-131318529/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-396897489/1000000000) := imul_px (-131318529/312500000) (-396897489/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-20410009/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-250557/4000000) := imul_px (-20410009/250000000) (-250557/4000000) hp5 hs5 (by norm_num)
  have hS5 : (831315807/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1208641689/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-6553435261/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5757579087/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp110 rp111 h1 h2
  have hx6r : (1820354158596516624039/47104000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (728929679253914783313/18841600000000000000) := imul_nn (1820354158596516624039/47104000000000000000) (728929679253914783313/18841600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (496139/524288) (518133/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1981/2048) (10997/524288) (by norm_num) hx6
  have hc6r : (2750711093/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2924033489/5000000000) := cos_encl2 _ (1981/2048) (isub (2750711093/5000000000) (2924033489/5000000000) (imul_nn (2837060177/5000000000) (567536881/1000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-21587271/1250000000) (21587271/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (811262707/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8352521257/10000000000) := sin_encl2 _ (1981/2048) (iadd (811262707/1000000000) (8352521257/10000000000) (imul_nn (2057917143/2500000000) (1646695951/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-59520751/5000000000) (59520751/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2750711093/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2924033489/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (811262707/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8352521257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1004002361/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1128728973/5000000000) := imul_nn (1004002361/5000000000) (1128728973/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (2961087681/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1031751/3200000) := imul_nn (2961087681/10000000000) (1031751/3200000) hp6 hs6 (by norm_num)
  have hS6 : (229414771/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1168685331/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-179617379/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-633339303/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp112 rp113 h1 h2
  have hx7r : (1976964929123137834461/47104000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (989552228666939627967/23552000000000000000) := imul_nn (1976964929123137834461/47104000000000000000) (989552228666939627967/23552000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2239285/524288) (2263243/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4397/1024) (11979/524288) (by norm_num) hx7
  have hc7r : (-1068039347/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-770711959/2000000000) := cos_encl2 _ (4397/1024) (isub (-1068039347/2500000000) (-770711959/2000000000) (imul_py (-2031694451/5000000000) (-4062328281/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_nx (-104384243/5000000000) (104384243/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-1846013057/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9041998629/10000000000) := sin_encl2 _ (4397/1024) (iadd (-1846013057/2000000000) (-9041998629/10000000000) (imul_py (-182744489/200000000) (-1141854933/1250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-18568167/2000000000) (18568167/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1068039347/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-770711959/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-1846013057/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-9041998629/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-151945927/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-80607287/625000000) := imul_px (-151945927/1000000000) (-80607287/625000000) hp7 hc7 (by norm_num)
  have hi7 : (-3282816381/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-756548249/2500000000) := imul_px (-3282816381/10000000000) (-756548249/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1075588533/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (846256183/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6875163961/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-21716993/39062500) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp114 rp115 h1 h2
  have hx8r : (2112627349242554581059/47104000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (4229827390438975363059/94208000000000000000) := imul_nn (2112627349242554581059/47104000000000000000) (4229827390438975363059/94208000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (909801/1048576) (961047/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1827/2048) (25623/1048576) (by norm_num) hx8
  have hc8r : (3042893197/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6468073187/10000000000) := cos_encl2 _ (1827/2048) (isub (3042893197/5000000000) (6468073187/10000000000) (imul_nn (6275992633/10000000000) (1569466737/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-190206239/10000000000) (190206239/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3814062173/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7937260163/10000000000) := sin_encl2 _ (1827/2048) (iadd (3814062173/5000000000) (7937260163/10000000000) (imul_nn (1945382571/2500000000) (311354169/400000000) pt18.2 hd8.1 (by norm_num)) (imul_px (-76702969/5000000000) (76702969/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (3042893197/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (6468073187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3814062173/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7937260163/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (37788391/200000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (53573323/250000000) := imul_nn (37788391/200000000) (53573323/250000000) hp8 hc8 (by norm_num)
  have hi8 : (2368260457/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (41088879/156250000) := imul_nn (2368260457/10000000000) (41088879/156250000) hp8 hs8 (by norm_num)
  have hS8 : (505074577/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1381989413/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-281681469/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-45779093/156250000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp116 rp117 h1 h2
  have hx9r : (558072521091244449339/11776000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (4469411865579232215987/94208000000000000000) := imul_nn (558072521091244449339/11776000000000000000) (4469411865579232215987/94208000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (893483/262144) (906965/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (7033/2048) (6741/262144) (by norm_num) hx9
  have hc9r : (-9649436079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2374494837/2500000000) := cos_encl2 _ (7033/2048) (isub (-9649436079/10000000000) (-2374494837/2500000000) (imul_py (-9575290641/10000000000) (-4786062393/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-37072719/5000000000) (37072719/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3129595071/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2636186959/10000000000) := sin_encl2 _ (7033/2048) (iadd (-3129595071/10000000000) (-2636186959/10000000000) (imul_py (-720841919/2500000000) (-1441207177/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-49245479/2000000000) (49245479/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9649436079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2374494837/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3129595071/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2636186959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-3003037587/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1379874399/5000000000) := imul_px (-3003037587/10000000000) (-1379874399/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-243493287/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-765974901/10000000000) := imul_px (-243493287/2500000000) (-765974901/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1037559029/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1384104427/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1370219163/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3695836853/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (233933204849218704249/4710400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (101820162643643136951/2048000000000000000) := imul_nn (233933204849218704249/4710400000000000000) (101820162643643136951/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (186137/32768) (187911/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (11689/2048) (887/32768) (by norm_num) hx10
  have hc10r : (4118932447/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8535662789/10000000000) := cos_encl2 _ (11689/2048) (isub (4118932447/5000000000) (8535662789/10000000000) (imul_nn (8385227239/10000000000) (2097075111/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-29472469/2000000000) (29472469/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-5670997517/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5214875683/10000000000) := sin_encl2 _ (11689/2048) (iadd (-5670997517/10000000000) (-5214875683/10000000000) (imul_py (-2721966921/5000000000) (-2720969679/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-9082547/400000000) (9082547/400000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4118932447/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8535662789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-5670997517/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-5214875683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (281983967/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2511813731/10000000000) := imul_nn (281983967/1250000000) (2511813731/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-834410273/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-714025467/5000000000) := imul_px (-834410273/5000000000) (-714025467/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (658686153/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1056004517/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3574848599/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-5123887787/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp120 rp121 h1 h2
  have hx11r : (1218081641728004124603/23552000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (4877599538620618455771/94208000000000000000) := imul_nn (1218081641728004124603/23552000000000000000) (4877599538620618455771/94208000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (190491/131072) (197861/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (1517/1024) (3685/131072) (by norm_num) hx11
  have hc11r : (611947391/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1172343381/10000000000) := cos_encl2 _ (1517/1024) (isub (611947391/10000000000) (1172343381/10000000000) (imul_nn (891969059/10000000000) (892321713/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-70005417/2500000000) (70005417/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9931085203/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (199703911/200000000) := sin_encl2 _ (1517/1024) (iadd (9931085203/10000000000) (199703911/200000000) (imul_nn (9956172221/10000000000) (2490027133/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-12543509/5000000000) (12543509/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (611947391/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1172343381/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9931085203/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (199703911/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (39707313/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (1281077/39062500) := imul_nn (39707313/2500000000) (1281077/39062500) hp11 hc11 (by norm_num)
  have hi11 : (257758569/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2793295859/10000000000) := imul_nn (257758569/1000000000) (2793295859/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3452260017/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5607978297/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1143027877/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-291323991/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp122 rp123 h1 h2
  have hx12r : (2524563275011014738417/47104000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (5054590859748633662481/94208000000000000000) := imul_nn (2524563275011014738417/47104000000000000000) (5054590859748633662481/94208000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3491469/1048576) (3552627/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6879/2048) (30579/1048576) (by norm_num) hx12
  have hc12r : (-9827714593/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9697820989/10000000000) := cos_encl2 _ (6879/2048) (isub (-9827714593/10000000000) (-9697820989/10000000000) (imul_py (-976484391/1000000000) (-1220086459/1250000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-62870683/10000000000) (62870683/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2440647477/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1870198041/10000000000) := sin_encl2 _ (6879/2048) (iadd (-2440647477/10000000000) (-1870198041/10000000000) (imul_py (-17247049/80000000) (-2154964393/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-17797897/625000000) (17797897/625000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9827714593/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9697820989/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2440647477/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1870198041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1312525437/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2396814761/10000000000) := imul_px (-1312525437/5000000000) (-2396814761/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-130382781/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-231109559/5000000000) := imul_px (-130382781/2000000000) (-231109559/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (827209143/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (200697721/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-5224025413/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1396405523/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp124 rp125 h1 h2
  have hx13r : (2605883384256312699441/47104000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (521740709215340572431/9420800000000000000) := imul_nn (2605883384256312699441/47104000000000000000) (521740709215340572431/9420800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5302045/1048576) (5364963/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (10417/2048) (31459/1048576) (by norm_num) hx13
  have hc13r : (3372843313/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3933034217/10000000000) := cos_encl2 _ (10417/2048) (isub (3372843313/10000000000) (3933034217/10000000000) (imul_nn (1826058289/5000000000) (456720119/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-55854653/2000000000) (55854653/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9418218659/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1838958337/2000000000) := sin_encl2 _ (10417/2048) (iadd (-9418218659/10000000000) (-1838958337/2000000000) (imul_py (-9308599837/10000000000) (-9304410507/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_px (-54809411/5000000000) (54809411/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (3372843313/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3933034217/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9418218659/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1838958337/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (398449053/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (503402793/5000000000) := imul_nn (398449053/5000000000) (503402793/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-301367679/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1086221831/5000000000) := imul_px (-301367679/1250000000) (-1086221831/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (1624107249/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (2108984561/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1526993369/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-1241313677/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp126 rp127 h1 h2
  have hx14r : (33514675569220436661/588800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (671018922268352282223/11776000000000000000) := imul_nn (33514675569220436661/588800000000000000) (671018922268352282223/11776000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (48685/131072) (56787/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (103/256) (4051/131072) (by norm_num) hx14
  have hc14r : (2269009951/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (1165310099/1250000000) := cos_encl2 _ (103/256) (isub (2269009951/2500000000) (1165310099/1250000000) (imul_nn (9197062937/10000000000) (9201457659/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-121023133/10000000000) (121023133/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (3629503379/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2100073279/5000000000) := sin_encl2 _ (103/256) (iadd (3629503379/10000000000) (2100073279/5000000000) (imul_nn (1956944931/5000000000) (156630403/400000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-284386483/10000000000) (284386483/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2269009951/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1165310099/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (3629503379/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2100073279/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1028416703/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (2294305389/10000000000) := imul_nn (1028416703/5000000000) (2294305389/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (822526559/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1033675381/10000000000) := imul_nn (822526559/10000000000) (1033675381/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (736188131/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (6512274511/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3406220143/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-3931579327/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp128 rp129 h1 h2
  have hx15r : (2751267974260646183889/47104000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (21517542777020478903/368000000000000000) := imul_nn (2751267974260646183889/47104000000000000000) (21517542777020478903/368000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (121851/65536) (126021/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (3873/2048) (2085/65536) (by norm_num) hx15
  have hc15r : (-1725318787/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1422558559/5000000000) := cos_encl2 _ (3873/2048) (isub (-1725318787/5000000000) (-1422558559/5000000000) (imul_py (-3148674093/10000000000) (-3147080599/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-301963481/10000000000) (301963481/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (4693189761/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9591530401/10000000000) := sin_encl2 _ (3873/2048) (iadd (4693189761/5000000000) (9591530401/10000000000) (imul_nn (9486553251/10000000000) (9268903/9765625) pt39.2 hd15.1 (by norm_num)) (imul_nx (-100173729/10000000000) (100173729/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-1725318787/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1422558559/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (4693189761/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (9591530401/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-204663859/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-124044797/2000000000) := imul_px (-204663859/2500000000) (-124044797/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (1023096321/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2275567437/10000000000) := imul_nn (1023096321/5000000000) (2275567437/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2862285219/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2946025263/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1191561911/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-165601189/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp130 rp131 h1 h2
  have hx16r : (1408418232828525839739/23552000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1409942463479509285773/23552000000000000000) := imul_nn (1408418232828525839739/23552000000000000000) (1409942463479509285773/23552000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (1704823/524288) (1738889/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (3363/1024) (17033/524288) (by norm_num) hx16
  have hc16r : (-1988936697/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9847126367/10000000000) := cos_encl2 _ (3363/1024) (isub (-1988936697/2000000000) (-9847126367/10000000000) (imul_py (-9898516803/10000000000) (-9893293049/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-23083341/5000000000) (23083341/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-108914087/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-549356011/5000000000) := sin_encl2 _ (3363/1024) (iadd (-108914087/625000000) (-549356011/5000000000) (imul_py (-177630459/1250000000) (-710146871/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-8039543/250000000) (8039543/250000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-1988936697/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9847126367/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-108914087/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-549356011/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-2279830089/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-82804081/400000000) := imul_px (-2279830089/10000000000) (-82804081/400000000) hp16 hc16 (by norm_num)
  have hi16 : (-399498869/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-115487803/5000000000) := imul_px (-399498869/10000000000) (-115487803/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (58245513/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3821948501/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-5165746513/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-235873437/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp133 rp134 h1 h2
  have hx17r : (719607148953263537421/11776000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (5763087427773418455987/94208000000000000000) := imul_nn (719607148953263537421/11776000000000000000) (5763087427773418455987/94208000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 9 (2390307/524288) (2425053/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (9405/2048) (17373/524288) (by norm_num) hx17
  have hc17r : (-1527129443/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-434259221/5000000000) := cos_encl2 _ (9405/2048) (isub (-1527129443/10000000000) (-434259221/5000000000) (imul_py (-599076421/5000000000) (-1197495043/10000000000) pt132.1 hd17.1 (by norm_num)) (imul_nx (-328976601/10000000000) (328976601/10000000000) pt132.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (-9967664449/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1976561807/2000000000) := sin_encl2 _ (9405/2048) (iadd (-9967664449/10000000000) (-1976561807/2000000000) (imul_py (-1985592403/2000000000) (-9922511469/10000000000) pt132.2 hd17.1 (by norm_num)) (imul_nx (-19851217/5000000000) (19851217/5000000000) pt132.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1527129443/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-434259221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (-9967664449/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1976561807/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-339000349/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-88231009/5000000000) := imul_px (-339000349/10000000000) (-88231009/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-2212675383/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-2007948643/10000000000) := imul_px (-2212675383/10000000000) (-2007948643/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (243454781/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3645486483/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (-922302737/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (-3894936139/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp136 rp137 h1 h2
  have hx18r : (367062400097434234977/5888000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (293967716452914699801/4710400000000000000) := imul_nn (367062400097434234977/5888000000000000000) (293967716452914699801/4710400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 9 (6073137/1048576) (6144207/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (11931/2048) (35535/1048576) (by norm_num) hx18
  have hc18r : (4408373359/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2280319439/2500000000) := cos_encl2 _ (11931/2048) (isub (4408373359/5000000000) (2280319439/2500000000) (imul_nn (8966436377/10000000000) (8971588097/10000000000) pt135.1 hd18.1 (by norm_num)) (imul_nx (-149689659/10000000000) (149689659/10000000000) pt135.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (-2360558893/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-411050837/1000000000) := sin_encl2 _ (11931/2048) (iadd (-2360558893/5000000000) (-411050837/1000000000) (imul_py (-13803379/31250000) (-1103636219/2500000000) pt135.2 hd18.1 (by norm_num)) (imul_px (-152018253/5000000000) (152018253/5000000000) pt135.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (4408373359/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (2280319439/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (-2360558893/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-411050837/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (1734671663/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (982115243/5000000000) := imul_nn (1734671663/10000000000) (982115243/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-1016673731/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-5054573/62500000) := imul_px (-1016673731/10000000000) (-5054573/62500000) hp18 hs18 (by norm_num)
  have hS18 : (494531611/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (5609716969/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (-8395095627/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (-4703667819/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-262955483/1000000000) (-865430319/10000000000) hM hS18 (by norm_num)
  have e2 := imul_px (-45316233047/2500000000) (-396291787/39062500) hT hI18 (by norm_num)
  have e3 := icmul (15612044967/5000000000) (8839037187/2500000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (-38167599271/2500000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (-66959979043/10000000000) := iadd (-38167599271/2500000000) (-66959979043/10000000000) (iadd (-91947243509/5000000000) (-102316127791/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (42665068017/10000000000) (121123690683/10000000000) hT hS18 (by norm_num)
  have f2 := imul_nx (205785467/1000000000) (983800269/2500000000) hM hI18 (by norm_num)
  have f3 := icmul (-9150063579/5000000000) (-45491157/31250000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (53287037181/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (137365963171/10000000000) := isub (53287037181/10000000000) (137365963171/10000000000) (isub (38729866941/10000000000) (119065836013/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-920733041/10000000000) (-189729713/2500000000) hM hr18 (by norm_num)
  have u2 := imul_px (-21951780313/10000000000) (-17443067019/10000000000) hT hi18 (by norm_num)
  have hY := iadd (-11436256677/5000000000) (-18201985871/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2338383269/625000000) (530140039/125000000) hT hr18 (by norm_num)
  have v2 := imul_nx (35382011/1000000000) (119141453/2500000000) hM hi18 (by norm_num)
  have hYI := isub (9234391623/2500000000) (4205738301/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-583084986263/1250000000) (-930858590673/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6740132207/5000000000) (26989706289/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-458125322379/5000000000) (-3229468039/40000000) hw hr18 (by norm_num)
  have g2 := imul_px (-137198627/500000000) (-136273961/1250000000) hwi hi18 (by norm_num)
  have hZ := iadd (-459497308649/5000000000) (-404228600719/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (584595817/2500000000) (5301400391/10000000000) hwi hr18 (by norm_num)
  have g4 := imul_nx (188203707969/5000000000) (23712287539/500000000) hw hi18 (by norm_num)
  have hZI := isub (-58988420939/1250000000) (-371106015547/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-147824008859/10000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (-2963328989/500000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (939799667/312500000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (2929477413/250000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2963328989/500000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_neg (d := (2963328989/500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (939799667/312500000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (17/32) (9/16) (2034117/94208) (1806453/8388608) (2963328989/500000000) (939799667/312500000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (2034117/94208) ≤ t) (h4 : t ≤ (509079/23552)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2034117/94208) ≤ t ∧ t ≤ (509079/23552) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp102 rp103 h1 h2
  have hx2r : (704971231738579940319/47104000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (176433336766364405943/11776000000000000000) := imul_nn (704971231738579940319/47104000000000000000) (176433336766364405943/11776000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (629119/262144) (633473/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1233/512) (2177/262144) (by norm_num) hx2
  have hc2r : (-7484687791/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7373251077/10000000000) := cos_encl2 _ (1233/512) (isub (-7484687791/10000000000) (-7373251077/10000000000) (imul_py (-1857274381/2500000000) (-58037823/78125000) pt45.1 hd2.1 (by norm_num)) (imul_px (-55590267/10000000000) (55590267/10000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (6631989411/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1688902887/2500000000) := sin_encl2 _ (1233/512) (iadd (6631989411/10000000000) (1688902887/2500000000) (imul_nn (1338737013/2000000000) (3346957947/5000000000) pt45.2 hd2.1 (by norm_num)) (imul_nx (-30847827/5000000000) (30847827/5000000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7484687791/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7373251077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (6631989411/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1688902887/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5179067811/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4992631803/10000000000) := imul_px (-5179067811/10000000000) (-4992631803/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4490703071/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2337289897/5000000000) := imul_nn (4490703071/10000000000) (2337289897/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (4820932189/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5007368197/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4490703071/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2337289897/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp104 rp105 h1 h2
  have hx3r : (1117352966393407055913/47104000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (559280445303325341921/23552000000000000000) := imul_nn (1117352966393407055913/47104000000000000000) (559280445303325341921/23552000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2554027/524288) (2567509/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (10003/2048) (6741/524288) (by norm_num) hx3
  have hc3r : (316722173/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (73484461/400000000) := cos_encl2 _ (10003/2048) (isub (316722173/2000000000) (73484461/400000000) (imul_nn (342058101/2000000000) (342086377/2000000000) pt48.1 hd3.1 (by norm_num)) (imul_nx (-3166991/250000000) (3166991/250000000) pt48.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2468656773/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9829829161/10000000000) := sin_encl2 _ (10003/2048) (iadd (-2468656773/2500000000) (-9829829161/10000000000) (imul_py (-9852635321/10000000000) (-2462955233/2500000000) pt48.2 hd3.1 (by norm_num)) (imul_px (-21991771/10000000000) (21991771/10000000000) pt48.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (316722173/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (73484461/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2468656773/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9829829161/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (853626059/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1024861031/10000000000) := imul_nn (853626059/10000000000) (1024861031/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1377178299/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1324662283/2500000000) := imul_px (-1377178299/2500000000) (-1324662283/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (709319781/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1508057307/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-8144081/80000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-312034669/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp106 rp107 h1 h2
  have hx4r : (1409942463478105745043/47104000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (35286667353250278081/1177600000000000000) := imul_nn (1409942463478105745043/47104000000000000000) (35286667353250278081/1177600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (5032819/1048576) (5066893/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9863/2048) (17037/1048576) (by norm_num) hx4
  have hc4r : (174339503/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1195048993/10000000000) := cos_encl2 _ (9863/2048) (isub (174339503/2000000000) (1195048993/10000000000) (imul_nn (1033305049/10000000000) (1033441459/10000000000) pt51.1 hd4.1 (by norm_num)) (imul_nx (-80803767/5000000000) (80803767/5000000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-9963247691/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4964176307/5000000000) := sin_encl2 _ (9863/2048) (iadd (-9963247691/10000000000) (-4964176307/5000000000) (imul_py (-9946456593/10000000000) (-310785741/312500000) pt51.2 hd4.1 (by norm_num)) (imul_px (-8395549/5000000000) (8395549/5000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (174339503/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1195048993/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-9963247691/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4964176307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (79934989/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (286095797/5000000000) := imul_nn (79934989/2000000000) (286095797/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2385210399/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4552168293/10000000000) := imul_px (-2385210399/5000000000) (-4552168293/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (6074233193/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3302210411/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5788430923/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-5176237631/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp108 rp109 h1 h2
  have hx5r : (3273785018124816358539/94208000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (81933104302449227421/2355200000000000000) := imul_nn (3273785018124816358539/94208000000000000000) (81933104302449227421/2355200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (874165/262144) (884043/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (1717/512) (4939/262144) (by norm_num) hx5
  have hc5r : (-4907956103/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9734917509/10000000000) := cos_encl2 _ (1717/512) (isub (-4907956103/5000000000) (-9734917509/10000000000) (imul_py (-9776282443/10000000000) (-1221818409/1250000000) pt54.1 hd5.1 (by norm_num)) (imul_nx (-39629763/10000000000) (39629763/10000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2287595271/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-76753447/400000000) := sin_encl2 _ (1717/512) (iadd (-2287595271/10000000000) (-76753447/400000000) (imul_py (-525850597/2500000000) (-1051514529/5000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-184192883/10000000000) (184192883/10000000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4907956103/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9734917509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2287595271/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-76753447/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4174485739/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1968482091/5000000000) := imul_px (-4174485739/10000000000) (-1968482091/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-972862597/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-48500599/625000000) := imul_px (-972862597/10000000000) (-48500599/625000000) hp5 hs5 (by norm_num)
  have hS5 : (949873727/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4167901/15625000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-84516169/125000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1190449443/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp110 rp111 h1 h2
  have hx6r : (3644648396265863687157/94208000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (182429423767120418331/4710400000000000000) := imul_nn (3644648396265863687157/94208000000000000000) (182429423767120418331/4710400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (1036133/1048576) (1080475/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2067/2048) (22171/1048576) (by norm_num) hx6
  have hc6r : (257228159/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1100739517/2000000000) := cos_encl2 _ (2067/2048) (isub (257228159/500000000) (1100739517/2000000000) (imul_nn (5323535257/10000000000) (1331181377/2500000000) pt57.1 hd6.1 (by norm_num)) (imul_px (-178972077/10000000000) (178972077/10000000000) pt57.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (8349995089/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4288529123/5000000000) := sin_encl2 _ (2067/2048) (iadd (8349995089/10000000000) (4288529123/5000000000) (imul_nn (528911289/625000000) (8464472711/10000000000) pt57.2 hd6.1 (by norm_num)) (imul_px (-22517107/2000000000) (22517107/2000000000) pt57.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (257228159/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1100739517/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (8349995089/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4288529123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1877752117/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2124525231/10000000000) := imul_nn (1877752117/10000000000) (2124525231/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (761931597/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (66217943/200000000) := imul_nn (761931597/2500000000) (66217943/200000000) hp6 hs6 (by norm_num)
  have hS6 : (3777499571/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4791981871/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-928391783/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-528270013/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp112 rp113 h1 h2
  have hx7r : (3958208914664046248343/94208000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (247655498192845819029/5888000000000000000) := imul_nn (3958208914664046248343/94208000000000000000) (247655498192845819029/5888000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (4526197/1048576) (4574091/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (8887/2048) (23947/1048576) (by norm_num) hx7
  have hc7r : (-77141799/200000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-686159891/2000000000) := cos_encl2 _ (8887/2048) (isub (-77141799/200000000) (-686159891/2000000000) (imul_py (-3644419897/10000000000) (-910867377/2500000000) pt60.1 hd7.1 (by norm_num)) (imul_nx (-212670053/10000000000) (212670053/10000000000) pt60.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-2348872719/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4613301271/5000000000) := sin_encl2 _ (8887/2048) (iadd (-2348872719/2500000000) (-4613301271/5000000000) (imul_py (-931226093/1000000000) (-1163729061/1250000000) pt60.2 hd7.1 (by norm_num)) (imul_nx (-41614973/5000000000) (41614973/5000000000) pt60.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-77141799/200000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-686159891/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-2348872719/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4613301271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-54873363/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-287056593/2500000000) := imul_px (-54873363/400000000) (-287056593/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (-3341652567/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-3087976579/10000000000) := imul_px (-3341652567/10000000000) (-3087976579/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (300708187/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3643755499/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-7055219699/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1432331661/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp114 rp115 h1 h2
  have hx8r : (4229827390435261065417/94208000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1058600020597282820433/23552000000000000000) := imul_nn (4229827390435261065417/94208000000000000000) (1058600020597282820433/23552000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (961031/1048576) (1012217/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1927/2048) (25593/1048576) (by norm_num) hx8
  have hc8r : (5691474209/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3043850263/5000000000) := cos_encl2 _ (1927/2048) (isub (5691474209/10000000000) (3043850263/5000000000) (imul_nn (5888710099/10000000000) (1472616159/2500000000) pt63.1 hd8.1 (by norm_num)) (imul_px (-19723589/1000000000) (19723589/1000000000) pt63.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3967406907/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (205619063/250000000) := sin_encl2 _ (1927/2048) (iadd (3967406907/5000000000) (205619063/250000000) (imul_nn (8078584663/10000000000) (8080991671/10000000000) pt63.2 hd8.1 (by norm_num)) (imul_px (-143770849/10000000000) (143770849/10000000000) pt63.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (5691474209/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (3043850263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3967406907/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (205619063/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (441749921/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (2016911913/10000000000) := imul_nn (441749921/2500000000) (2016911913/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (492695319/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1362470233/5000000000) := imul_nn (492695319/2000000000) (1362470233/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (208633259/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1415166853/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-35872993/78125000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-1502193089/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp116 rp117 h1 h2
  have hx9r : (1117352966393878971057/23552000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1118560890606199130769/23552000000000000000) := imul_nn (1117352966393878971057/23552000000000000000) (1118560890606199130769/23552000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1813855/524288) (1840801/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (3569/1024) (13473/524288) (by norm_num) hx9
  have hc9r : (-9501553197/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2331306833/2500000000) := cos_encl2 _ (3569/1024) (isub (-9501553197/10000000000) (-2331306833/2500000000) (imul_py (-9414944607/10000000000) (-4705917961/5000000000) pt66.1 hd9.1 (by norm_num)) (imul_nx (-8660859/1000000000) (8660859/1000000000) pt66.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3612227067/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1563614623/5000000000) := sin_encl2 _ (3569/1024) (iadd (-3612227067/10000000000) (-1563614623/5000000000) (imul_py (-421285571/1250000000) (-673834349/2000000000) pt66.2 hd9.1 (by norm_num)) (imul_nx (-241942499/10000000000) (241942499/10000000000) pt66.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9501553197/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2331306833/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3612227067/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1563614623/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-591402879/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1354776841/5000000000) := imul_px (-591402879/2000000000) (-1354776841/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1124174881/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-908652971/10000000000) := imul_px (-1124174881/10000000000) (-908652971/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (243130157/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (295111373/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1143183597/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3913039149/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (468372748160386593387/9420800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (25482559055581957437/512000000000000000) := imul_nn (468372748160386593387/9420800000000000000) (25482559055581957437/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (3006333/524288) (3034755/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (11799/2048) (14211/524288) (by norm_num) hx10
  have hc10r : (8530137083/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2200900649/2500000000) := cos_encl2 _ (11799/2048) (isub (8530137083/10000000000) (2200900649/2500000000) (imul_nn (8665277661/10000000000) (4334231009/5000000000) pt69.1 hd10.1 (by norm_num)) (imul_nx (-67570289/5000000000) (67570289/5000000000) pt69.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-5220717873/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1187240821/2500000000) := sin_encl2 _ (11799/2048) (iadd (-5220717873/10000000000) (-1187240821/2500000000) (imul_py (-4985756337/10000000000) (-249196241/500000000) pt69.2 hd10.1 (by norm_num)) (imul_px (-1835637/78125000) (1835637/78125000) pt69.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8530137083/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2200900649/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-5220717873/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1187240821/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1167954039/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2590661139/10000000000) := imul_nn (1167954039/5000000000) (2590661139/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-384078869/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-260092929/2000000000) := imul_px (-384078869/2500000000) (-260092929/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (3551558863/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5541774869/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-7252233461/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2606751897/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp120 rp121 h1 h2
  have hx11r : (2438799769308449027889/47104000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1220718127581376008777/23552000000000000000) := imul_nn (2438799769308449027889/47104000000000000000) (1220718127581376008777/23552000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (1582225/1048576) (1641327/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (787/512) (29551/1048576) (by norm_num) hx11
  have hc11r : (55011649/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (123693243/2000000000) := cos_encl2 _ (787/512) (isub (55011649/10000000000) (123693243/2000000000) (imul_nn (42084007/1250000000) (21050363/625000000) pt72.1 hd11.1 (by norm_num)) (imul_px (-281660407/10000000000) (281660407/10000000000) pt72.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9980865729/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000763671/2000000000) := sin_encl2 _ (787/512) (iadd (9980865729/10000000000) (2000763671/2000000000) (imul_nn (9990357601/10000000000) (9994326483/10000000000) pt72.2 hd11.1 (by norm_num)) (imul_px (-296621/312500000) (296621/312500000) pt72.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (55011649/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (123693243/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9980865729/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000763671/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (14278121/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (173012047/10000000000) := imul_nn (14278121/10000000000) (173012047/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (323813261/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (5465831/19531250) := imul_nn (323813261/1250000000) (5465831/19531250) hp11 hs11 (by norm_num)
  have hS11 : (445729623/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1428696729/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4661727373/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-1207499161/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp122 rp123 h1 h2
  have hx12r : (5054590859744911228371/94208000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1265013792367879859547/23552000000000000000) := imul_nn (5054590859744911228371/94208000000000000000) (1265013792367879859547/23552000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3552505/1048576) (3613447/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3499/1024) (30471/1048576) (by norm_num) hx12
  have hc12r : (-9702187959/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-381603259/400000000) := cos_encl2 _ (3499/1024) (isub (-9702187959/10000000000) (-381603259/400000000) (imul_py (-9623166287/10000000000) (-9619103147/10000000000) pt75.1 hd12.1 (by norm_num)) (imul_nx (-9877709/1250000000) (9877709/1250000000) pt75.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-187434869/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2438522669/10000000000) := sin_encl2 _ (3499/1024) (iadd (-187434869/625000000) (-2438522669/10000000000) (imul_py (-42489287/156250000) (-543633241/2000000000) pt75.2 hd12.1 (by norm_num)) (imul_nx (-17477721/625000000) (17477721/625000000) pt75.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9702187959/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-381603259/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-187434869/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2438522669/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2591521837/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2357829467/10000000000) := imul_px (-2591521837/10000000000) (-2357829467/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-320417/4000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-602680451/10000000000) := imul_px (-320417/4000000) (-602680451/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (974315147/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3356957449/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-5462769873/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-3017678773/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp124 rp125 h1 h2
  have hx13r : (5217407092149681256083/94208000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (130576185394761640197/2355200000000000000) := imul_nn (5217407092149681256083/94208000000000000000) (130576185394761640197/2355200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (2682157/524288) (2713811/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (10539/2048) (15827/524288) (by norm_num) hx13
  have hc13r : (490701823/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (4475407551/10000000000) := cos_encl2 _ (10539/2048) (isub (490701823/1250000000) (4475407551/10000000000) (imul_nn (1049888469/2500000000) (4201468259/10000000000) pt78.1 hd13.1 (by norm_num)) (imul_nx (-68484823/2500000000) (68484823/2500000000) pt78.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4600696833/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1788718867/2000000000) := sin_encl2 _ (10539/2048) (iadd (-4600696833/5000000000) (-1788718867/2000000000) (imul_py (-4537280697/5000000000) (-9070426607/10000000000) pt78.2 hd13.1 (by norm_num)) (imul_px (-7927017/625000000) (7927017/625000000) pt78.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (490701823/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (4475407551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4600696833/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1788718867/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (927500787/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (572823051/5000000000) := imul_nn (927500787/10000000000) (572823051/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-471087411/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2113093531/10000000000) := imul_px (-471087411/2000000000) (-2113093531/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (950907967/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (4502603551/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-488637933/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-320673269/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp126 rp127 h1 h2
  have hx14r : (67101892226788646943/1177600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (167936083287957630501/2944000000000000000) := imul_nn (67101892226788646943/1177600000000000000) (167936083287957630501/2944000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (453911/1048576) (518889/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (475/1024) (32489/1048576) (by norm_num) hx14
  have hc14r : (440018587/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9081914883/10000000000) := cos_encl2 _ (475/1024) (isub (440018587/500000000) (9081914883/10000000000) (imul_nn (8938996913/10000000000) (894328971/1000000000) pt81.1 hd14.1 (by norm_num)) (imul_px (-138625173/10000000000) (138625173/10000000000) pt81.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (4194854023/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (2375599017/5000000000) := sin_encl2 _ (475/1024) (iadd (4194854023/10000000000) (2375599017/5000000000) (imul_nn (55899403/125000000) (4474099817/10000000000) pt81.2 hd14.1 (by norm_num)) (imul_px (-277098217/10000000000) (277098217/10000000000) pt81.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (440018587/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (9081914883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (4194854023/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2375599017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1994360863/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (558775253/2500000000) := imul_nn (1994360863/10000000000) (558775253/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (950647647/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1169291683/10000000000) := imul_nn (950647647/10000000000) (1169291683/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (3896176797/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (6737704563/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-6867559281/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-3961480621/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp128 rp129 h1 h2
  have hx15r : (5508490950913514062707/94208000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (5385201126278777661/92000000000000000) := imul_nn (5508490950913514062707/94208000000000000000) (5385201126278777661/92000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (504079/262144) (520689/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (4003/2048) (8305/262144) (by norm_num) hx15
  have hc15r : (-4038169881/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-862191237/2500000000) := cos_encl2 _ (4003/2048) (isub (-4038169881/10000000000) (-862191237/2500000000) (imul_py (-3744406971/10000000000) (-1871263929/5000000000) pt84.1 hd15.1 (by norm_num)) (imul_px (-29376291/1000000000) (29376291/1000000000) pt84.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (9149228491/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9391135423/10000000000) := sin_encl2 _ (4003/2048) (iadd (9149228491/10000000000) (9391135423/10000000000) (imul_nn (2316963819/2500000000) (4636254319/5000000000) pt84.2 hd15.1 (by norm_num)) (imul_nx (-23725357/2000000000) (23725357/2000000000) pt84.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-4038169881/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-862191237/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (9149228491/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (9391135423/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-479023029/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-375908381/5000000000) := imul_px (-479023029/5000000000) (-375908381/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (49862367/250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (557006053/2500000000) := imul_nn (49862367/250000000) (557006053/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (2938130739/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (5985887801/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-4873064601/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-1733456409/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp130 rp131 h1 h2
  have hx16r : (2819884926957153286257/47104000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (352866673532390274351/5888000000000000000) := imul_nn (2819884926957153286257/47104000000000000000) (352866673532390274351/5888000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (3477203/1048576) (3545389/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (3429/1024) (34093/1048576) (by norm_num) hx16
  have hc16r : (-2463318183/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-303575851/312500000) := cos_encl2 _ (3429/1024) (isub (-2463318183/2500000000) (-303575851/312500000) (imul_py (-489321819/500000000) (-305664487/312500000) pt87.1 hd16.1 (by norm_num)) (imul_nx (-522159/78125000) (522159/78125000) pt87.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-74182319/312500000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1736362743/10000000000) := sin_encl2 _ (3429/1024) (iadd (-74182319/312500000) (-1736362743/10000000000) (imul_py (-2055641749/10000000000) (-1027277601/5000000000) pt87.2 hd16.1 (by norm_num)) (imul_nx (-318192459/10000000000) (318192459/10000000000) pt87.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-2463318183/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-303575851/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-74182319/312500000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1736362743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-2258874069/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1021102743/5000000000) := imul_px (-2258874069/10000000000) (-1021102743/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-272102107/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-182512537/5000000000) := imul_px (-272102107/5000000000) (-182512537/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (67925667/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (788736463/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-1083453763/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-2098481483/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp133 rp134 h1 h2
  have hx17r : (1440771856942421462823/23552000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1442329415979250010769/23552000000000000000) := imul_nn (1440771856942421462823/23552000000000000000) (1442329415979250010769/23552000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 9 (2425043/524288) (2459949/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (9541/2048) (17453/524288) (by norm_num) hx17
  have hc17r : (-173825493/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102005299/5000000000) := cos_encl2 _ (9541/2048) (isub (-173825493/2000000000) (-102005299/5000000000) (imul_py (-134179431/2500000000) (-536420339/10000000000) pt90.1 hd17.1 (by norm_num)) (imul_nx (-332409741/10000000000) (332409741/10000000000) pt90.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (-1000345309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490546689/2500000000) := sin_encl2 _ (9541/2048) (iadd (-1000345309/1000000000) (-2490546689/2500000000) (imul_py (-9985586317/10000000000) (-9980053529/10000000000) pt90.2 hd17.1 (by norm_num)) (imul_nx (-17866773/10000000000) (17866773/10000000000) pt90.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-173825493/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-102005299/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (-1000345309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2490546689/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-48233389/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-41450037/10000000000) := imul_px (-48233389/2500000000) (-41450037/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-2220619937/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-2024076283/10000000000) := imul_px (-2220619937/10000000000) (-2024076283/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (243161557/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1951116139/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (-477368047/625000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (-2061278883/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1829171381/10000000000) (-106383181/5000000000) hM hS17 (by norm_num)
  have e2 := imul_px (-10318361413/625000000) (-5563331163/625000000) hT hI17 (by norm_num)
  have e3 := icmul (-819967613/2500000000) (-704650629/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (-170202824441/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (-89930715599/10000000000) := iadd (-170202824441/10000000000) (-89930715599/10000000000) (iadd (-166922953989/10000000000) (-8922606497/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5250287203/5000000000) (42173584109/5000000000) hT hS17 (by norm_num)
  have f2 := imul_nx (901809511/5000000000) (3580260353/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (-37750538929/10000000000) (-34409296811/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (2583100679/625000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (192470541/16000000) := isub (2583100679/625000000) (192470541/16000000) (isub (6920314053/10000000000) (20635887299/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (18134391/10000000000) (18087521/2000000000) hM hr17 (by norm_num)
  have u2 := imul_px (-47998937539/10000000000) (-21851689753/5000000000) hT hi17 (by norm_num)
  have hY := iadd (-11995200787/2500000000) (-43612941901/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4170279457/10000000000) (-894979459/10000000000) hT hr17 (by norm_num)
  have v2 := imul_nx (885533373/10000000000) (260228899/2500000000) hM hi17 (by norm_num)
  have hYI := isub (-5211195053/10000000000) (-27820513/156250000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-467476522379/1000000000) (-4664367390103/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1686856643/1250000000) (27018883747/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (1933382009/1000000000) (9019190781/1000000000) hw hr17 (by norm_num)
  have g2 := imul_px (-5999867193/10000000000) (-2731461219/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (13333952897/10000000000) (87460446591/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-521284933/10000000000) (-6992027/1250000000) hwi hr17 (by norm_num)
  have g4 := imul_nx (18882070819/200000000) (41523507427/400000000) hw hi17 (by norm_num)
  have hZI := isub (-64913060663/625000000) (-472079738583/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-148330990977/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (-13102317269/2000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7425729367/2000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (118271452921/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13102317269/2000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_neg (d := (13102317269/2000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (7425729367/2000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (17/32) (9/16) (509079/23552) (465537/2097152) (13102317269/2000000000) (7425729367/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (495/23) ≤ t) (h4 : t ≤ (2029719/94208)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (495/23) ≤ t ∧ t ≤ (2029719/94208) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp139 rp140 h1 h2
  have hx2r : (34310785437671193/2300000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (703447001090377712823/47104000000000000000) := imul_nn (34310785437671193/2300000000000000) (703447001090377712823/47104000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2465417/1048576) (2482551/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (151/64) (8567/1048576) (by norm_num) hx2
  have hc2r : (-1430221821/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3517848683/5000000000) := cos_encl2 _ (151/64) (isub (-1430221821/2000000000) (-3517848683/5000000000) (imul_py (-7093521611/10000000000) (-354664243/500000000) pt138.1 hd2.1 (by norm_num)) (imul_px (-28793747/5000000000) (28793747/5000000000) pt138.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (6990352257/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1421299493/2000000000) := sin_encl2 _ (151/64) (iadd (6990352257/10000000000) (1421299493/2000000000) (imul_nn (1762076809/2500000000) (3524271243/5000000000) pt138.2 hd2.1 (by norm_num)) (imul_nx (-57954979/10000000000) (57954979/10000000000) pt138.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1430221821/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3517848683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (6990352257/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1421299493/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-193688619/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1165495211/2500000000) := imul_px (-193688619/400000000) (-1165495211/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (289495897/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4812007689/10000000000) := imul_nn (289495897/625000000) (4812007689/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (206311381/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1334504789/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (289495897/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4812007689/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp142 rp143 h1 h2
  have hx3r : (54381308289025311/2300000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2229874235944951981281/94208000000000000000) := imul_nn (54381308289025311/2300000000000000) (2229874235944951981281/94208000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2513499/524288) (2527141/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (9845/2048) (6821/524288) (by norm_num) hx3
  have hc3r : (5102411/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (53774973/500000000) := cos_encl2 _ (9845/2048) (isub (5102411/62500000) (53774973/500000000) (imul_nn (47295129/500000000) (11824783/125000000) pt141.1 hd3.1 (by norm_num)) (imul_nx (-6475841/500000000) (6475841/500000000) pt141.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2491865637/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4971002761/5000000000) := sin_encl2 _ (9845/2048) (iadd (-2491865637/2500000000) (-4971002761/5000000000) (imul_py (-995515529/1000000000) (-497715639/500000000) pt141.2 hd3.1 (by norm_num)) (imul_px (-6153629/5000000000) (6153629/5000000000) pt141.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (5102411/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (53774973/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2491865637/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4971002761/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (42521107/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (115947029/2000000000) := imul_nn (42521107/1000000000) (115947029/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (-167901303/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-5178251529/10000000000) := imul_px (-167901303/312500000) (-5178251529/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1116599119/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5917754301/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-46306709/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-71532/1953125) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp145 rp146 h1 h2
  have hx4r : (68621570875388421/2300000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (140689400217985423041/4710400000000000000) := imul_nn (68621570875388421/2300000000000000) (140689400217985423041/4710400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (4930835/1048576) (4965101/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (151/32) (17133/1048576) (by norm_num) hx4
  have hc4r : (-2494711/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (226999483/10000000000) := cos_encl2 _ (151/32) (isub (-2494711/250000000) (226999483/10000000000) (imul_nn (2544051/400000000) (7951221/1250000000) pt144.1 hd4.1 (by norm_num)) (imul_nx (-32677943/2000000000) (32677943/2000000000) pt144.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2500209257/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999742351/1000000000) := sin_encl2 _ (151/32) (iadd (-2500209257/2500000000) (-999742351/1000000000) (imul_py (-1249974711/1250000000) (-199969257/200000000) pt144.2 hd4.1 (by norm_num)) (imul_px (-51967/500000000) (51967/500000000) pt144.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2494711/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (226999483/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2500209257/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-999742351/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-45753217/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (104079757/10000000000) := imul_px (-45753217/10000000000) (104079757/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2292702757/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1097374423/2500000000) := imul_px (-2292702757/5000000000) (-1097374423/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2768621189/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3010917029/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2663156429/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-1188935383/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp148 rp149 h1 h2
  have hx5r : (159334353330883533/4600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (326670671018963546781/9420800000000000000) := imul_nn (159334353330883533/4600000000000000) (326670671018963546781/9420800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3378401/1048576) (3417887/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6637/2048) (19743/1048576) (by norm_num) hx5
  have hc5r : (-2492385117/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9930508563/10000000000) := cos_encl2 _ (6637/2048) (isub (-2492385117/2500000000) (-9930508563/10000000000) (imul_py (-2487726609/2500000000) (-1989828519/2000000000) pt147.1 hd5.1 (by norm_num)) (imul_nx (-1164627/625000000) (1164627/625000000) pt147.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-73564803/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-401071143/5000000000) := sin_encl2 _ (6637/2048) (iadd (-73564803/625000000) (-401071143/5000000000) (imul_py (-6185483/62500000) (-494750927/5000000000) pt147.2 hd5.1 (by norm_num)) (imul_nx (-11709973/625000000) (11709973/625000000) pt147.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2492385117/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9930508563/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-73564803/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-401071143/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4031852621/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3819072183/10000000000) := imul_px (-4031852621/10000000000) (-3819072183/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-238006913/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-154243827/5000000000) := imul_px (-238006913/5000000000) (-154243827/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1505389757/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3524419/16000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-1450581671/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-2532114593/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp151 rp152 h1 h2
  have hx6r : (177384187453484979/4600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (727353647624781003291/18841600000000000000) := imul_nn (177384187453484979/4600000000000000) (727353647624781003291/18841600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (113071/131072) (118609/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (905/1024) (2769/131072) (by norm_num) hx6
  have hc6r : (386094573/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6505595551/10000000000) := cos_encl2 _ (905/1024) (isub (386094573/625000000) (6505595551/10000000000) (imul_nn (3170423361/5000000000) (6342261997/10000000000) pt150.1 hd6.1 (by norm_num)) (imul_px (-81666777/5000000000) (81666777/5000000000) pt150.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1519152973/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (983182597/1250000000) := sin_encl2 _ (905/1024) (iadd (1519152973/2000000000) (983182597/1250000000) (imul_nn (3864875091/5000000000) (7731475459/10000000000) pt150.2 hd6.1 (by norm_num)) (imul_px (-133985317/10000000000) (133985317/10000000000) pt150.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (386094573/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6505595551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1519152973/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (983182597/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1065997603/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (593631829/2500000000) := imul_nn (1065997603/5000000000) (593631829/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (1310732477/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (114834999/400000000) := imul_nn (1310732477/5000000000) (114834999/400000000) hp6 hs6 (by norm_num)
  have hS6 : (3637384963/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4577289191/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-318086173/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2193354211/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp154 rp155 h1 h2
  have hx7r : (192645104756383521/4600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (987412700458052331669/23552000000000000000) := imul_nn (192645104756383521/4600000000000000) (987412700458052331669/23552000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2191657/524288) (2215639/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (269/64) (11991/524288) (by norm_num) hx7
  have hc7r : (-20300141/40000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1168596199/2500000000) := cos_encl2 _ (269/64) (isub (-20300141/40000000) (-1168596199/2500000000) (imul_py (-4875347577/10000000000) (-4874072469/10000000000) pt153.1 hd7.1 (by norm_num)) (imul_nx (-199687673/10000000000) (199687673/10000000000) pt153.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-8842539953/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8617248101/10000000000) := sin_encl2 _ (269/64) (iadd (-8842539953/10000000000) (-8617248101/10000000000) (imul_py (-8731035793/10000000000) (-8728752261/10000000000) pt153.2 hd7.1 (by norm_num)) (imul_nx (-696901/62500000) (696901/62500000) pt153.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-20300141/40000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1168596199/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-8842539953/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-8617248101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1698523793/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1472133917/10000000000) := imul_px (-1698523793/10000000000) (-1472133917/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-295944043/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-271388509/1000000000) := imul_px (-295944043/1000000000) (-271388509/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (193886117/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1552577637/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-76753777/125000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-4907239301/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp157 rp158 h1 h2
  have hx8r : (205864712626211199/4600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (4220682006538663525713/94208000000000000000) := imul_nn (205864712626211199/4600000000000000) (4220682006538663525713/94208000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (808343/1048576) (859753/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1629/2048) (25705/1048576) (by norm_num) hx8
  have hc8r : (6822747491/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7174987453/10000000000) := cos_encl2 _ (1629/2048) (isub (6822747491/10000000000) (7174987453/10000000000) (imul_nn (1749453957/2500000000) (1749979779/2500000000) pt156.1 hd8.1 (by norm_num)) (imul_px (-175068337/10000000000) (175068337/10000000000) pt156.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3483882237/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7313105117/10000000000) := sin_encl2 _ (1629/2048) (iadd (3483882237/5000000000) (7313105117/10000000000) (imul_nn (178484047/250000000) (7141507711/10000000000) pt156.2 hd8.1 (by norm_num)) (imul_px (-85798703/5000000000) (85798703/5000000000) pt156.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (6822747491/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7174987453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3483882237/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7313105117/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (248118633/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1113789879/5000000000) := imul_nn (248118633/1250000000) (1113789879/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1013569503/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1135230203/5000000000) := imul_nn (1013569503/5000000000) (1135230203/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1961905117/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (666591879/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-2056581577/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-527355779/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp160 rp161 h1 h2
  have hx9r : (54381308289048279/1150000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (4459748471888103601809/94208000000000000000) := imul_nn (54381308289048279/1150000000000000) (4459748471888103601809/94208000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1733187/524288) (1760189/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (6823/2048) (13501/524288) (by norm_num) hx9
  have hc9r : (-9868756879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-610516219/625000000) := cos_encl2 _ (6823/2048) (isub (-9868756879/10000000000) (-610516219/625000000) (imul_py (-4910068087/5000000000) (-9816880209/10000000000) pt159.1 hd9.1 (by norm_num)) (imul_nx (-9724141/2000000000) (9724141/2000000000) pt159.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2140980487/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-65383823/400000000) := sin_encl2 _ (6823/2048) (iadd (-2140980487/10000000000) (-65383823/400000000) (imul_py (-1888101041/10000000000) (-1887475021/10000000000) pt159.2 hd9.1 (by norm_num)) (imul_nx (-126439723/5000000000) (126439723/5000000000) pt159.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9868756879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-610516219/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2140980487/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-65383823/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2867485481/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1324968129/5000000000) := imul_px (-2867485481/10000000000) (-1324968129/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-622087517/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-443433559/10000000000) := imul_px (-622087517/10000000000) (-443433559/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1056324753/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1341399387/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-4735250671/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1540106227/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp163 rp164 h1 h2
  have hx10r : (22795592420631789/460000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (101600015486273751357/2048000000000000000) := imul_nn (22795592420631789/460000000000000) (101600015486273751357/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (5843819/1048576) (5900437/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (11469/2048) (28309/1048576) (by norm_num) hx10
  have hc10r : (1516608477/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7926681401/10000000000) := cos_encl2 _ (11469/2048) (isub (1516608477/2000000000) (7926681401/10000000000) (imul_nn (3876724283/5000000000) (387813761/500000000) pt162.1 hd10.1 (by norm_num)) (imul_nx (-170406181/10000000000) (170406181/10000000000) pt162.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1304261903/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6100208129/10000000000) := sin_encl2 _ (11469/2048) (iadd (-1304261903/2000000000) (-6100208129/10000000000) (imul_py (-6311908961/10000000000) (-6309608683/10000000000) pt162.2 hd10.1 (by norm_num)) (imul_px (-104700277/5000000000) (104700277/5000000000) pt162.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1516608477/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7926681401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1304261903/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-6100208129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (241547887/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (542664763/2500000000) := imul_nn (241547887/1250000000) (542664763/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-1785809069/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-310902629/2000000000) := imul_px (-1785809069/10000000000) (-310902629/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2988707849/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2426728913/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-326052987/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-4634725599/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp166 rp167 h1 h2
  have hx11r : (118695816003472983/2300000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (4867053595210847297097/94208000000000000000) := imul_nn (118695816003472983/2300000000000000) (4867053595210847297097/94208000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (175755/131072) (183157/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (701/512) (3701/131072) (by norm_num) hx11
  have hc11r : (862738473/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (71236241/312500000) := cos_encl2 _ (701/512) (isub (862738473/5000000000) (71236241/312500000) (imul_nn (20021191/100000000) (1001458779/5000000000) pt165.1 hd11.1 (by norm_num)) (imul_px (-138321077/5000000000) (138321077/5000000000) pt165.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4868451063/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1970783627/2000000000) := sin_encl2 _ (701/512) (iadd (4868451063/5000000000) (1970783627/2000000000) (imul_nn (4896728643/5000000000) (391894519/400000000) pt165.2 hd11.1 (by norm_num)) (imul_px (-1413879/250000000) (1413879/250000000) pt165.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (862738473/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (71236241/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4868451063/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1970783627/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (415510521/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (591654097/10000000000) := imul_nn (415510521/10000000000) (591654097/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (293091809/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2557560129/10000000000) := imul_nn (293091809/1250000000) (2557560129/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (340421837/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5445111923/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1044081317/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-207716547/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp169 rp170 h1 h2
  have hx12r : (246005758328919237/4600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (5043662240302862111067/94208000000000000000) := imul_nn (246005758328919237/4600000000000000) (5043662240302862111067/94208000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3370149/1048576) (3431259/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3321/1024) (30555/1048576) (by norm_num) hx12
  have hc12r : (-9978007133/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982938069/2000000000) := cos_encl2 _ (3321/1024) (isub (-9978007133/10000000000) (-1982938069/2000000000) (imul_py (-4974230289/5000000000) (-99442369/100000000) pt168.1 hd12.1 (by norm_num)) (imul_nx (-5909311/2000000000) (5909311/2000000000) pt168.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-651930933/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-72364467/1000000000) := sin_encl2 _ (3321/1024) (iadd (-651930933/5000000000) (-72364467/1000000000) (imul_py (-7921629/78125000) (-126692253/1250000000) pt168.2 hd12.1 (by norm_num)) (imul_nx (-144946677/5000000000) (144946677/5000000000) pt168.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9978007133/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1982938069/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-651930933/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-72364467/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-616516423/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1133665859/5000000000) := imul_px (-616516423/2500000000) (-1133665859/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-322249621/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-82743003/5000000000) := imul_px (-322249621/10000000000) (-82743003/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (469076339/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (635556041/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-4498574889/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-560662869/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp172 rp173 h1 h2
  have hx13r : (253929986388599301/4600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (520612644487928595717/9420800000000000000) := imul_nn (253929986388599301/4600000000000000) (520612644487928595717/9420800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5176487/1048576) (5239641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2543/512) (31577/1048576) (by norm_num) hx13
  have hc13r : (2224134161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808172793/10000000000) := cos_encl2 _ (2543/512) (isub (2224134161/10000000000) (2808172793/10000000000) (imul_nn (503116579/2000000000) (2516724059/10000000000) pt171.1 hd13.1 (by norm_num)) (imul_nx (-145724367/5000000000) (145724367/5000000000) pt171.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4876956943/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1199743423/1250000000) := sin_encl2 _ (2543/512) (iadd (-4876956943/5000000000) (-1199743423/1250000000) (imul_py (-483906241/500000000) (-193474729/200000000) pt171.2 hd13.1 (by norm_num)) (imul_px (-37894533/5000000000) (37894533/5000000000) pt171.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (2224134161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (2808172793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4876956943/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1199743423/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (485016871/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (16587121/250000000) := imul_nn (485016871/10000000000) (16587121/250000000) hp13 hc13 (by norm_num)
  have hi13 : (-2304549779/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2093024103/10000000000) := imul_px (-2304549779/10000000000) (-2093024103/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (1423169549/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (768253009/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1700781167/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-4335675579/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp175 rp176 h1 h2
  have hx14r : (3265833445397721/57500000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (669568100501395802661/11776000000000000000) := imul_nn (3265833445397721/57500000000000) (669568100501395802661/11776000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (260497/1048576) (325231/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (143/512) (32367/1048576) (by norm_num) hx14
  have hc14r : (4761410009/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9697590819/10000000000) := cos_encl2 _ (143/512) (isub (4761410009/5000000000) (9697590819/10000000000) (imul_nn (1200989463/1250000000) (9612495133/10000000000) pt174.1 hd14.1 (by norm_num)) (imul_px (-42547843/5000000000) (42547843/5000000000) pt174.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (2458770603/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (3053512813/10000000000) := sin_encl2 _ (143/512) (iadd (2458770603/10000000000) (3053512813/10000000000) (imul_nn (2755485033/10000000000) (2756798383/10000000000) pt174.2 hd14.1 (by norm_num)) (imul_px (-29671443/1000000000) (29671443/1000000000) pt174.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4761410009/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (9697590819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (2458770603/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (3053512813/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1987246241/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (549423411/2500000000) := imul_nn (1987246241/10000000000) (549423411/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (513102487/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (691995139/10000000000) := imul_nn (513102487/10000000000) (691995139/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (341041579/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (6038958689/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-6290022181/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-91092011/250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp178 rp179 h1 h2
  have hx15r : (268096969909025829/4600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (21471019320831215421/368000000000000000) := imul_nn (268096969909025829/4600000000000000) (21471019320831215421/368000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (1816963/1048576) (1883773/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (1807/1024) (33405/1048576) (by norm_num) hx15
  have hc15r : (-559752639/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-20160217/125000000) := cos_encl2 _ (1807/1024) (isub (-559752639/2500000000) (-20160217/125000000) (imul_py (-385280547/2000000000) (-1925425181/10000000000) pt177.1 hd15.1 (by norm_num)) (imul_px (-312607821/10000000000) (312607821/10000000000) pt177.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1218293081/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (4937032407/5000000000) := sin_encl2 _ (1807/1024) (iadd (1218293081/1250000000) (4937032407/5000000000) (imul_nn (1961543001/2000000000) (9812694457/10000000000) pt177.2 hd15.1 (by norm_num)) (imul_nx (-61370357/10000000000) (61370357/10000000000) pt177.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-559752639/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-20160217/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1218293081/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (4937032407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-244047941/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-10095567/312500000) := imul_px (-244047941/5000000000) (-10095567/312500000) hp15 hc15 (by norm_num)
  have hi15 : (390451653/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2152509/10000000) := imul_nn (390451653/2000000000) (2152509/10000000) hp15 hs15 (by norm_num)
  have hS15 : (730579977/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1143180109/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1084440979/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-18639643/125000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp181 rp182 h1 h2
  have hx16r : (137243141750822679/2300000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1406894002179405662511/23552000000000000000) := imul_nn (137243141750822679/2300000000000000) (1406894002179405662511/23552000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (3273923/1048576) (3342141/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (6461/2048) (34109/1048576) (by norm_num) hx16
  have hc16r : (-10003421051/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989548373/10000000000) := cos_encl2 _ (6461/2048) (isub (-10003421051/10000000000) (-9989548373/10000000000) (imul_py (-4999564901/5000000000) (-4996919811/5000000000) pt180.1 hd16.1 (by norm_num)) (imul_nx (-4291249/10000000000) (4291249/10000000000) pt180.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-457181667/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (193409063/10000000000) := sin_encl2 _ (6461/2048) (iadd (-457181667/10000000000) (193409063/10000000000) (imul_py (-329803/25000000) (-32962851/2500000000) pt180.2 hd16.1 (by norm_num)) (imul_nx (-325260467/10000000000) (325260467/10000000000) pt180.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-10003421051/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9989548373/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-457181667/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (193409063/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-2102961897/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-962873603/5000000000) := imul_px (-2102961897/10000000000) (-962873603/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-96110683/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (508241/125000000) := imul_px (-96110683/10000000000) (508241/125000000) hp16 hs16 (by norm_num)
  have hS16 : (819358011/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3790153339/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-4433874599/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-9065701/62500000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp184 rp185 h1 h2
  have hx17r : (70122030265368081/1150000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (5750626955486255281809/94208000000000000000) := imul_nn (70122030265368081/1150000000000000) (5750626955486255281809/94208000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 9 (4641801/1048576) (4711415/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4567/1024) (34807/1048576) (by norm_num) hx17
  have hc17r : (-2818983577/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67961131/312500000) := cos_encl2 _ (4567/1024) (isub (-2818983577/10000000000) (-67961131/312500000) (imul_py (-1248778943/5000000000) (-2496181883/10000000000) pt183.1 hd17.1 (by norm_num)) (imul_nx (-321425691/10000000000) (321425691/10000000000) pt183.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (-9765993879/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2398712127/2500000000) := sin_encl2 _ (4567/1024) (iadd (-9765993879/10000000000) (-2398712127/2500000000) (imul_py (-9683088589/10000000000) (-4838876899/5000000000) pt183.2 hd17.1 (by norm_num)) (imul_nx (-8290529/1000000000) (8290529/1000000000) pt183.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2818983577/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-67961131/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (-9765993879/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2398712127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-572750373/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-404418687/10000000000) := imul_px (-572750373/10000000000) (-404418687/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-198421753/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-1784262553/10000000000) := imul_px (-198421753/1000000000) (-1784262553/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (123303819/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (846433663/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (-6418092129/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (-3234774713/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1650439/8388608) := rpow_mid 18 (by norm_num) rp187 rp188 h1 h2
  have hx18r : (35768350503953397/575000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (293332123703353136307/4710400000000000000) := imul_nn (35768350503953397/575000000000000) (293332123703353136307/4710400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 9 (2965977/524288) (3001383/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (11655/2048) (17703/524288) (by norm_num) hx18
  have hc18r : (4051772889/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (8485266239/10000000000) := cos_encl2 _ (11655/2048) (isub (4051772889/5000000000) (8485266239/10000000000) (imul_nn (8292041161/10000000000) (1037096357/1250000000) pt186.1 hd18.1 (by norm_num)) (imul_nx (-188495383/10000000000) (188495383/10000000000) pt186.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (-5862583197/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5299106753/10000000000) := sin_encl2 _ (11655/2048) (iadd (-5862583197/10000000000) (-5299106753/10000000000) (imul_py (-111648723/200000000) (-27896269/50000000) pt186.2 hd18.1 (by norm_num)) (imul_px (-280147047/10000000000) (280147047/10000000000) pt186.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (4051772889/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (8485266239/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (-5862583197/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-5299106753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (1456655063/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (1669456283/10000000000) := imul_nn (1456655063/10000000000) (1669456283/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-115344953/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-952542367/10000000000) := imul_px (-115344953/1000000000) (-952542367/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (1703262701/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1011038187/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (-7571541659/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (-104682927/250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-442329207/2000000000) (-86493809/1250000000) hM hS18 (by norm_num)
  have e2 := imul_px (-81564739537/5000000000) (-22529586463/2500000000) hT hI18 (by norm_num)
  have e3 := icmul (13109895567/5000000000) (15025106547/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (-5564853359/400000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (-6076008323/1000000000) := iadd (-5564853359/400000000) (-6076008323/1000000000) (iadd (-165341125109/10000000000) (-22702574081/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (36657175521/10000000000) (108914498657/10000000000) hT hS18 (by norm_num)
  have f2 := imul_nx (1701097563/10000000000) (828137369/2500000000) hM hI18 (by norm_num)
  have f3 := icmul (-1038104577/500000000) (-8572881303/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (50490388651/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (63987746317/5000000000) := isub (50490388651/10000000000) (63987746317/5000000000) (isub (6668925209/2000000000) (53606700547/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-182596781/2500000000) (-591766119/10000000000) hM hr18 (by norm_num)
  have u2 := imul_px (-12425581833/5000000000) (-20500368333/10000000000) hT hi18 (by norm_num)
  have hY := iadd (-2558155079/1000000000) (-5273033613/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (7837437567/2500000000) (17984285503/5000000000) hT hr18 (by norm_num)
  have v2 := imul_nx (12092823/312500000) (50463417/1000000000) hM hi18 (by norm_num)
  have hYI := isub (15422558049/5000000000) (3558160067/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4644502851077/10000000000) (-2317068854117/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (26902173913/10000000000) (20198513529/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-155075889323/2000000000) (-675034015533/10000000000) hw hr18 (by norm_num)
  have g2 := imul_px (-1164898297/2500000000) (-2562546041/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (-780039039803/10000000000) (-338798280787/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3918718783/10000000000) (843013383/1250000000) hwi hr18 (by norm_num)
  have g4 := imul_nx (5517765627/125000000) (267859981533/5000000000) hw hi18 (by norm_num)
  have hZI := isub (-531801244283/10000000000) (-54334642887/1250000000) g3 g4 (by norm_num)
  have hPR2 : (-660932793/50000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (-51106328953/10000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (15118772759/5000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (27635135101/2500000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (51106328953/10000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_neg (d := (51106328953/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (15118772759/5000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (9/16) (19/32) (2029719/94208) (1650439/8388608) (51106328953/10000000000) (15118772759/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (2029719/94208) ≤ t) (h4 : t ≤ (1015959/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2029719/94208) ≤ t ∧ t ≤ (1015959/47104) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp139 rp140 h1 h2
  have hx2r : (703447001088530668533/47104000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (352104558207702174903/23552000000000000000) := imul_nn (703447001088530668533/47104000000000000000) (352104558207702174903/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (620561/262144) (624879/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (4865/2048) (2159/262144) (by norm_num) hx2
  have hc2r : (-7263273441/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3574412069/5000000000) := cos_encl2 _ (4865/2048) (isub (-7263273441/10000000000) (-3574412069/5000000000) (imul_py (-720617099/1000000000) (-7205926589/10000000000) pt189.1 hd2.1 (by norm_num)) (imul_px (-57102451/10000000000) (57102451/10000000000) pt189.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (859218479/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6992682039/10000000000) := sin_encl2 _ (4865/2048) (iadd (859218479/1250000000) (6992682039/10000000000) (imul_nn (3466548681/5000000000) (6933332509/10000000000) pt189.2 hd2.1 (by norm_num)) (imul_nx (-5934953/1000000000) (5934953/1000000000) pt189.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7263273441/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3574412069/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (859218479/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6992682039/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1229541269/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2368470349/5000000000) := imul_px (-1229541269/2500000000) (-2368470349/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2277335071/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4734940089/10000000000) := imul_nn (2277335071/5000000000) (4734940089/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1270458731/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2631529651/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2277335071/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4734940089/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp142 rp143 h1 h2
  have hx3r : (1114937117970627931491/47104000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1116145042183867555041/47104000000000000000) := imul_nn (1114937117970627931491/47104000000000000000) (1116145042183867555041/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5054275/1048576) (5081277/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4949/1024) (13501/1048576) (by norm_num) hx3
  have hc3r : (1075345843/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1331085741/10000000000) := cos_encl2 _ (4949/1024) (isub (1075345843/10000000000) (1331085741/10000000000) (imul_nn (601582961/5000000000) (601632831/5000000000) pt190.1 hd3.1 (by norm_num)) (imul_nx (-127820079/10000000000) (127820079/10000000000) pt190.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9942836357/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4955514023/5000000000) := sin_encl2 _ (4949/1024) (iadd (-9942836357/10000000000) (-4955514023/5000000000) (imul_py (-9927343641/10000000000) (-4963260381/5000000000) pt190.2 hd3.1 (by norm_num)) (imul_px (-3873179/2500000000) (3873179/2500000000) pt190.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1075345843/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1331085741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9942836357/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4955514023/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (280044667/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (717505879/10000000000) := imul_nn (280044667/5000000000) (717505879/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-2679783621/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2581058521/5000000000) := imul_px (-2679783621/5000000000) (-2581058521/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2820962129/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5980565181/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-8048971/100000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-427176953/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp145 rp146 h1 h2
  have hx4r : (1406894002178005156401/47104000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (70420911641495326401/2355200000000000000) := imul_nn (1406894002178005156401/47104000000000000000) (70420911641495326401/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (4965091/1048576) (4999453/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9731/2048) (17181/1048576) (by norm_num) hx4
  have hc4r : (4537621/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (277192453/5000000000) := cos_encl2 _ (9731/2048) (isub (4537621/200000000) (277192453/5000000000) (imul_nn (390606757/10000000000) (390659199/10000000000) pt191.1 hd4.1 (by norm_num)) (imul_nx (-163725707/10000000000) (163725707/10000000000) pt191.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4999383669/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9984624043/10000000000) := sin_encl2 _ (9731/2048) (iadd (-4999383669/5000000000) (-9984624043/10000000000) (imul_py (-2498091589/2500000000) (-399641001/400000000) pt191.2 hd4.1 (by norm_num)) (imul_px (-3200491/5000000000) (3200491/5000000000) pt191.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4537621/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (277192453/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4999383669/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9984624043/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1992301/200000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (50837337/2000000000) := imul_nn (1992301/200000000) (50837337/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4584456557/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4383877921/10000000000) := imul_px (-4584456557/10000000000) (-4383877921/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1435384827/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3117375933/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5389353657/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-2405527437/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp148 rp149 h1 h2
  have hx5r : (3266706710185935290073/94208000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (163512293207954000541/4710400000000000000) := imul_nn (3266706710185935290073/94208000000000000000) (163512293207954000541/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3417857/1048576) (3457279/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3357/1024) (19711/1048576) (by norm_num) hx5
  have hc5r : (-9932295153/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4939650531/5000000000) := cos_encl2 _ (3357/1024) (isub (-9932295153/10000000000) (-4939650531/5000000000) (imul_py (-619167079/625000000) (-9904922951/10000000000) pt192.1 hd5.1 (by norm_num)) (imul_nx (-25621889/10000000000) (25621889/10000000000) pt192.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-154924489/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294138817/2500000000) := sin_encl2 _ (3357/1024) (iadd (-154924489/1000000000) (-294138817/2500000000) (imul_py (-1363020489/10000000000) (-1362779669/10000000000) pt192.2 hd5.1 (by norm_num)) (imul_nx (-186224401/10000000000) (186224401/10000000000) pt192.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9932295153/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4939650531/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-154924489/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-294138817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2008394989/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3799378817/10000000000) := imul_px (-2008394989/5000000000) (-3799378817/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-313270561/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-452479293/10000000000) := imul_px (-313270561/5000000000) (-452479293/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (172474933/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2435373049/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-6015894779/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-5263534167/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp151 rp152 h1 h2
  have hx6r : (3636768238120202808999/94208000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (364070831719673946651/9420800000000000000) := imul_nn (3636768238120202808999/94208000000000000000) (364070831719673946651/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (948189/1048576) (992291/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1895/2048) (22051/1048576) (by norm_num) hx6
  have hc6r : (1169338579/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3091994381/5000000000) := cos_encl2 _ (1895/2048) (isub (1169338579/2000000000) (3091994381/5000000000) (imul_nn (60146757/100000000) (6016005957/10000000000) pt193.1 hd6.1 (by norm_num)) (imul_px (-33596561/2000000000) (33596561/2000000000) pt193.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (31438763/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2028620977/2500000000) := sin_encl2 _ (1895/2048) (iadd (31438763/40000000) (2028620977/2500000000) (imul_nn (7986204181/10000000000) (7987970477/10000000000) pt193.2 hd6.1 (by norm_num)) (imul_px (-126513431/10000000000) (126513431/10000000000) pt193.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1169338579/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3091994381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (31438763/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2028620977/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1008910939/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1128570791/5000000000) := imul_nn (1008910939/5000000000) (1128570791/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (2712551563/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1480883921/5000000000) := imul_nn (2712551563/10000000000) (1480883921/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (467821401/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4692514631/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-206458951/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-92070653/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp154 rp155 h1 h2
  have hx7r : (3949650801828505089501/94208000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (494241232281247989909/11776000000000000000) := imul_nn (3949650801828505089501/94208000000000000000) (494241232281247989909/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2215471/524288) (2239441/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (8701/2048) (11985/524288) (by norm_num) hx7
  have hc7r : (-4678421459/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1067092547/2500000000) := cos_encl2 _ (8701/2048) (isub (-4678421459/10000000000) (-1067092547/2500000000) (imul_py (-894796061/2000000000) (-2236405671/5000000000) pt194.1 hd7.1 (by norm_num)) (imul_nx (-102220577/5000000000) (102220577/5000000000) pt194.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-452281139/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1104842437/1250000000) := sin_encl2 _ (8701/2048) (iadd (-452281139/500000000) (-1104842437/1250000000) (imul_py (-4471674749/5000000000) (-4470506389/5000000000) pt194.2 hd7.1 (by norm_num)) (imul_nx (-51136641/5000000000) (51136641/5000000000) pt194.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4678421459/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1067092547/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-452281139/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1104842437/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1565784231/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-672132569/5000000000) := imul_px (-1565784231/10000000000) (-672132569/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-3027408631/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-347955099/1250000000) := imul_px (-3027408631/10000000000) (-347955099/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (2176786977/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3348249493/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-6330751847/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-5085407117/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp157 rp158 h1 h2
  have hx8r : (4220682006534957258819/94208000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2112627349244409722193/47104000000000000000) := imul_nn (4220682006534957258819/94208000000000000000) (2112627349244409722193/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (859239/1048576) (910233/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (27/32) (25497/1048576) (by norm_num) hx8
  have hc8r : (6463018791/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6828330809/10000000000) := cos_encl2 _ (27/32) (isub (6463018791/10000000000) (6828330809/10000000000) (imul_nn (1661173081/2500000000) (1661664319/2500000000) pt195.1 hd8.1 (by norm_num)) (imul_px (-181673533/10000000000) (181673533/10000000000) pt195.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (7307580851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (954128457/1250000000) := sin_encl2 _ (27/32) (iadd (7307580851/10000000000) (954128457/1250000000) (imul_nn (7469199867/10000000000) (2918519/3906250) pt195.2 hd8.1 (by norm_num)) (imul_px (-20202377/1250000000) (20202377/1250000000) pt195.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (6463018791/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (6828330809/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (7307580851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (954128457/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1880292817/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (1059977567/5000000000) := imul_nn (1880292817/10000000000) (1059977567/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (106300107/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (592446259/2500000000) := imul_nn (106300107/500000000) (592446259/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (2028539897/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5468204627/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-4204749707/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2715622081/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp160 rp161 h1 h2
  have hx9r : (1114937117971098826299/23552000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2232290084366833954449/47104000000000000000) := imul_nn (1114937117971098826299/23552000000000000000) (2232290084366833954449/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3520153/1048576) (3574119/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (433/128) (26983/1048576) (by norm_num) hx9
  have hc9r : (-488597289/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-602861561/625000000) := cos_encl2 _ (433/128) (isub (-488597289/500000000) (-602861561/625000000) (imul_py (-2427618229/2500000000) (-121340723/125000000) pt196.1 hd9.1 (by norm_num)) (imul_nx (-1921027/312500000) (1921027/312500000) pt196.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-659688217/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-53455071/250000000) := sin_encl2 _ (433/128) (iadd (-659688217/2500000000) (-53455071/250000000) (imul_py (-95554933/400000000) (-2388082383/10000000000) pt196.2 hd9.1 (by norm_num)) (imul_nx (-249879543/10000000000) (249879543/10000000000) pt196.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-488597289/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-602861561/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-659688217/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-53455071/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2839355857/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-654177833/2500000000) := imul_px (-2839355857/10000000000) (-654177833/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-766721243/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-580052283/10000000000) := imul_px (-766721243/10000000000) (-580052283/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1217723937/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (570298659/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-99429419/200000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-823918591/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp163 rp164 h1 h2
  have hx10r : (467360071236488223609/9420800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (50855044532479222077/1024000000000000000) := imul_nn (467360071236488223609/9420800000000000000) (50855044532479222077/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2950051/524288) (2978397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (11579/2048) (14173/524288) (by norm_num) hx10
  have hc10r : (61889573/78125000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8243072029/10000000000) := cos_encl2 _ (11579/2048) (isub (61889573/78125000) (8243072029/10000000000) (imul_nn (8080991799/10000000000) (4041972787/5000000000) pt197.1 hd10.1 (by norm_num)) (imul_nx (-31825291/2000000000) (31825291/2000000000) pt197.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1220988443/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5665727181/10000000000) := sin_encl2 _ (11579/2048) (iadd (-1220988443/2000000000) (-5665727181/10000000000) (imul_py (-5886410109/10000000000) (-5884259287/10000000000) pt197.2 hd10.1 (by norm_num)) (imul_px (-109266053/5000000000) (109266053/5000000000) pt197.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (61889573/78125000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8243072029/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1220988443/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-5665727181/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (201872519/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (18058401/80000000) := imul_nn (201872519/1000000000) (18058401/80000000) hp10 hc10 (by norm_num)
  have hi10 : (-66871607/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-1443794571/10000000000) := imul_px (-66871607/400000000) (-1443794571/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (3236449127/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (255439671/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-53146089/80000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-947893787/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp166 rp167 h1 h2
  have hx11r : (2433526797603567470523/47104000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2436163283457866438217/47104000000000000000) := imul_nn (2433526797603567470523/47104000000000000000) (2436163283457866438217/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (732555/524288) (761973/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (2919/2048) (14709/524288) (by norm_num) hx11
  have hc11r : (292936733/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (345498441/2000000000) := cos_encl2 _ (2919/2048) (isub (292936733/2500000000) (345498441/2000000000) (imul_nn (289866853/2000000000) (181238109/1250000000) pt198.1 hd11.1 (by norm_num)) (imul_px (-277587333/10000000000) (277587333/10000000000) pt198.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (615609953/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (198700157/200000000) := sin_encl2 _ (2919/2048) (iadd (615609953/625000000) (198700157/200000000) (imul_nn (9890436607/10000000000) (9894330491/10000000000) pt198.2 hd11.1 (by norm_num)) (imul_px (-40677359/10000000000) (40677359/10000000000) pt198.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (292936733/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (345498441/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (615609953/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (198700157/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (35270913/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (224183169/5000000000) := imul_nn (35270913/1250000000) (224183169/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (592977873/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (644651691/2500000000) := imul_nn (592977873/2500000000) (644651691/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (3518616431/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2778579879/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4271349633/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2160862171/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp169 rp170 h1 h2
  have hx12r : (5043662240299147725297/94208000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2524563275012873943387/47104000000000000000) := imul_nn (5043662240299147725297/94208000000000000000) (2524563275012873943387/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3430969/1048576) (3492295/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6761/2048) (30663/1048576) (by norm_num) hx12
  have hc12r : (-9919282479/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9822070511/10000000000) := cos_encl2 _ (6761/2048) (isub (-9919282479/10000000000) (-9822070511/10000000000) (imul_py (-1234098389/1250000000) (-4934282939/5000000000) pt199.1 hd12.1 (by norm_num)) (imul_nx (-46495367/10000000000) (46495367/10000000000) pt199.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1878697163/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1300607079/10000000000) := sin_encl2 _ (6761/2048) (iadd (-1878697163/10000000000) (-1300607079/10000000000) (imul_py (-49687251/312500000) (-158931221/1000000000) pt199.2 hd12.1 (by norm_num)) (imul_nx (-288705131/10000000000) (288705131/10000000000) pt199.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9919282479/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9822070511/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1878697163/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1300607079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1225775943/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2246151037/10000000000) := imul_px (-1225775943/5000000000) (-2246151037/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-116080059/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-297428117/10000000000) := imul_px (-116080059/2500000000) (-297428117/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (213412909/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3311008721/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-4735669869/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-153643143/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp172 rp173 h1 h2
  have hx13r : (5206126444875569541681/94208000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (260588338425817292037/4710400000000000000) := imul_nn (5206126444875569541681/94208000000000000000) (260588338425817292037/4710400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5238993/1048576) (5302063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (5147/1024) (31535/1048576) (by norm_num) hx13
  have hc13r : (350126569/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3374486623/10000000000) := cos_encl2 _ (5147/1024) (isub (350126569/1250000000) (3374486623/10000000000) (imul_nn (192940703/625000000) (3088447927/10000000000) pt200.1 hd13.1 (by norm_num)) (imul_nx (-35754837/1250000000) (35754837/1250000000) pt200.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9604006861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9413940973/10000000000) := sin_encl2 _ (5147/1024) (iadd (-9604006861/10000000000) (-9413940973/10000000000) (imul_py (-2377781127/2500000000) (-4753411663/5000000000) pt200.2 hd13.1 (by norm_num)) (imul_px (-92882353/10000000000) (92882353/10000000000) pt200.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (350126569/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3374486623/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9604006861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9413940973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (152704181/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (6378299/80000000) := imul_nn (152704181/2500000000) (6378299/80000000) hp13 hc13 (by norm_num)
  have hi13 : (-14182071/62500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2052897831/10000000000) := imul_px (-14182071/62500000) (-2052897831/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (1677881269/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (128384253/312500000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-7004801229/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-4511188119/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp175 rp176 h1 h2
  have hx14r : (66956810050093099701/1177600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (335146755692437021221/5888000000000000000) := imul_nn (66956810050093099701/1177600000000000000) (335146755692437021221/5888000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (325049/1048576) (389703/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (349/1024) (32327/1048576) (by norm_num) hx14
  have hc14r : (931727837/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9527858403/10000000000) := cos_encl2 _ (349/1024) (isub (931727837/1000000000) (9527858403/10000000000) (imul_nn (376813157/400000000) (1178100981/1250000000) pt201.1 hd14.1 (by norm_num)) (imul_px (-20610111/2000000000) (20610111/2000000000) pt201.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (1525226693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (227072799/625000000) := sin_encl2 _ (349/1024) (iadd (1525226693/5000000000) (227072799/625000000) (imul_nn (3341014837/10000000000) (3342603333/10000000000) pt201.2 hd14.1 (by norm_num)) (imul_px (-290561451/10000000000) (290561451/10000000000) pt201.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (931727837/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (9527858403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (1525226693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (227072799/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (243044161/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (539807109/2500000000) := imul_nn (243044161/1250000000) (539807109/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (636576351/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (823357399/10000000000) := imul_nn (636576351/10000000000) (823357399/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (3622234557/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1566881133/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-3184112439/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-11524471/31250000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp178 rp179 h1 h2
  have hx15r : (5496580946129070672849/94208000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (10747140524462923581/184000000000000000) := imul_nn (5496580946129070672849/94208000000000000000) (10747140524462923581/184000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (1883753/1048576) (1950103/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (117/64) (33175/1048576) (by norm_num) hx15
  have hc15r : (-2850944993/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-559435791/2500000000) := cos_encl2 _ (117/64) (isub (-2850944993/10000000000) (-559435791/2500000000) (imul_py (-2544980943/10000000000) (-1271853607/5000000000) pt202.1 hd15.1 (by norm_num)) (imul_px (-6119281/200000000) (6119281/200000000) pt202.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (9360717/9765625) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9751251233/10000000000) := sin_encl2 _ (117/64) (iadd (9360717/9765625) (9751251233/10000000000) (imul_nn (4832946343/5000000000) (1934146551/2000000000) pt202.2 hd15.1 (by norm_num)) (imul_nx (-40259239/5000000000) (40259239/5000000000) pt202.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-2850944993/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-559435791/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (9360717/9765625) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (9751251233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-77686911/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-448234979/10000000000) := imul_px (-77686911/1250000000) (-448234979/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (960007403/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2125736101/10000000000) := imul_nn (960007403/5000000000) (2125736101/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (3000739269/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (5819289553/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-556026259/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-1562094619/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp181 rp182 h1 h2
  have hx16r : (2813788004356950072699/47104000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (704209116414728737071/11776000000000000000) := imul_nn (2813788004356950072699/47104000000000000000) (704209116414728737071/11776000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 9 (1670783/524288) (1704833/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (6593/2048) (17025/524288) (by norm_num) hx16
  have hc16r : (-9995059161/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-496971311/500000000) := cos_encl2 _ (6593/2048) (isub (-9995059161/10000000000) (-496971311/500000000) (imul_py (-398794837/400000000) (-1245576807/1250000000) pt203.1 hd16.1 (by norm_num)) (imul_nx (-6297059/2500000000) (6297059/2500000000) pt203.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-1099424059/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-225759811/5000000000) := sin_encl2 _ (6593/2048) (iadd (-1099424059/10000000000) (-225759811/5000000000) (imul_py (-775676323/10000000000) (-387633679/5000000000) pt203.2 hd16.1 (by norm_num)) (imul_nx (-40468467/1250000000) (40468467/1250000000) pt203.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (-9995059161/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-496971311/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-1099424059/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-225759811/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (-262650503/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-119755303/625000000) := imul_px (-262650503/1250000000) (-119755303/625000000) hp16 hc16 (by norm_num)
  have hi16 : (-115562811/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-43521119/5000000000) := imul_px (-115562811/5000000000) (-43521119/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (179907049/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (780640941/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-2339667847/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (-1649136857/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1707652059/10000000000) (-365436193/10000000000) hM hS16 (by norm_num)
  have e2 := imul_px (-100925891907/10000000000) (-8882696831/2500000000) hT hI16 (by norm_num)
  have e3 := icmul (-262650503/78125000) (-119755303/39062500) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (-2725056167/200000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (-13310716217/2000000000) := iadd (-2725056167/200000000) (-13310716217/2000000000) (iadd (-51316771983/5000000000) (-35896223517/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19380559803/10000000000) (84185970383/10000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (83745231/1250000000) (2047209367/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (-115562811/312500000) (-43521119/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (4681506561/2500000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (87214018487/10000000000) := isub (4681506561/2500000000) (87214018487/10000000000) (isub (4333337609/2500000000) (16703201707/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (778409469/10000000000) (919276761/10000000000) hM hr16 (by norm_num)
  have u2 := imul_px (-4985015197/10000000000) (-468833019/2500000000) hT hi16 (by norm_num)
  have hY := iadd (-131456429/312500000) (-191211063/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-22659828667/5000000000) (-41282203439/10000000000) hT hr16 (by norm_num)
  have v2 := imul_nx (35360909/10000000000) (5055873/500000000) hM hi16 (by norm_num)
  have hYI := isub (-22710387397/5000000000) (-10329391087/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2327283195433/5000000000) (-1161047587769/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (26931351371/10000000000) (8088158649/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (222466569073/2500000000) (978019363047/10000000000) hw hr16 (by norm_num)
  have g2 := imul_px (-18693807/200000000) (-234416509/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (444465792971/5000000000) (488892473269/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-8497435751/10000000000) (-5160275429/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_nx (8084814437/2000000000) (107578955223/10000000000) hw hi16 (by norm_num)
  have hZI := isub (-58038195487/5000000000) (-22792173807/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-131144928683/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (-59357648291/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (38780243881/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (109686987407/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (59357648291/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_neg (d := (59357648291/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (38780243881/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (9/16) (19/32) (1015959/47104) (1763489/8388608) (59357648291/10000000000) (38780243881/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (495/23) ≤ t) (h4 : t ≤ (2029719/94208)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (495/23) ≤ t ∧ t ≤ (2029719/94208) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp204 rp205 h1 h2
  have hx2r : (34310785437671193/2300000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (703447001090377712823/47104000000000000000) := imul_nn (34310785437671193/2300000000000000) (703447001090377712823/47104000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (2465417/1048576) (2482551/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (151/64) (8567/1048576) (by norm_num) hx2
  have hc2r : (-1430221821/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3517848683/5000000000) := cos_encl2 _ (151/64) (isub (-1430221821/2000000000) (-3517848683/5000000000) (imul_py (-7093521611/10000000000) (-354664243/500000000) pt138.1 hd2.1 (by norm_num)) (imul_px (-28793747/5000000000) (28793747/5000000000) pt138.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (6990352257/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1421299493/2000000000) := sin_encl2 _ (151/64) (iadd (6990352257/10000000000) (1421299493/2000000000) (imul_nn (1762076809/2500000000) (3524271243/5000000000) pt138.2 hd2.1 (by norm_num)) (imul_nx (-57954979/10000000000) (57954979/10000000000) pt138.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1430221821/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3517848683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (6990352257/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1421299493/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4738456891/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2281042101/5000000000) := imul_px (-4738456891/10000000000) (-2281042101/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (566585193/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2354448197/5000000000) := imul_nn (566585193/1250000000) (2354448197/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (5261543109/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2718957899/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (566585193/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2354448197/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp206 rp207 h1 h2
  have hx3r : (54381308289025311/2300000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2229874235944951981281/94208000000000000000) := imul_nn (54381308289025311/2300000000000000) (2229874235944951981281/94208000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (2513499/524288) (2527141/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (9845/2048) (6821/524288) (by norm_num) hx3
  have hc3r : (5102411/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (53774973/500000000) := cos_encl2 _ (9845/2048) (isub (5102411/62500000) (53774973/500000000) (imul_nn (47295129/500000000) (11824783/125000000) pt141.1 hd3.1 (by norm_num)) (imul_nx (-6475841/500000000) (6475841/500000000) pt141.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-2491865637/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4971002761/5000000000) := sin_encl2 _ (9845/2048) (iadd (-2491865637/2500000000) (-4971002761/5000000000) (imul_py (-995515529/1000000000) (-497715639/500000000) pt141.2 hd3.1 (by norm_num)) (imul_px (-6153629/5000000000) (6153629/5000000000) pt141.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (5102411/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (53774973/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-2491865637/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4971002761/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (102715147/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (280084833/5000000000) := imul_nn (102715147/2500000000) (280084833/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1038302737/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2501745153/5000000000) := imul_px (-1038302737/2000000000) (-2501745153/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (5672403697/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (749760683/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-658832141/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-36824239/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp208 rp209 h1 h2
  have hx4r : (68621570875388421/2300000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (140689400217985423041/4710400000000000000) := imul_nn (68621570875388421/2300000000000000) (140689400217985423041/4710400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (4930835/1048576) (4965101/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (151/32) (17133/1048576) (by norm_num) hx4
  have hc4r : (-2494711/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (226999483/10000000000) := cos_encl2 _ (151/32) (isub (-2494711/250000000) (226999483/10000000000) (imul_nn (2544051/400000000) (7951221/1250000000) pt144.1 hd4.1 (by norm_num)) (imul_nx (-32677943/2000000000) (32677943/2000000000) pt144.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2500209257/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999742351/1000000000) := sin_encl2 _ (151/32) (iadd (-2500209257/2500000000) (-999742351/1000000000) (imul_py (-1249974711/1250000000) (-199969257/200000000) pt144.2 hd4.1 (by norm_num)) (imul_px (-51967/500000000) (51967/500000000) pt144.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2494711/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (226999483/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2500209257/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-999742351/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-43813431/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (49833559/5000000000) := imul_px (-43813431/10000000000) (49833559/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4390999423/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4203397367/10000000000) := imul_px (-4390999423/10000000000) (-4203397367/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2814295133/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3048876291/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-1262457891/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4497991279/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp210 rp211 h1 h2
  have hx5r : (159334353330883533/4600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (326670671018963546781/9420800000000000000) := imul_nn (159334353330883533/4600000000000000) (326670671018963546781/9420800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3378401/1048576) (3417887/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6637/2048) (19743/1048576) (by norm_num) hx5
  have hc5r : (-2492385117/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9930508563/10000000000) := cos_encl2 _ (6637/2048) (isub (-2492385117/2500000000) (-9930508563/10000000000) (imul_py (-2487726609/2500000000) (-1989828519/2000000000) pt147.1 hd5.1 (by norm_num)) (imul_nx (-1164627/625000000) (1164627/625000000) pt147.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-73564803/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-401071143/5000000000) := sin_encl2 _ (6637/2048) (iadd (-73564803/625000000) (-401071143/5000000000) (imul_py (-6185483/62500000) (-494750927/5000000000) pt147.2 hd5.1 (by norm_num)) (imul_nx (-11709973/625000000) (11709973/625000000) pt147.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2492385117/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9930508563/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-73564803/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-401071143/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-766817207/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-907935679/2500000000) := imul_px (-766817207/2000000000) (-907935679/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-9053297/200000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-293356013/10000000000) := imul_px (-9053297/200000000) (-293356013/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1794504231/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1233004933/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-2751248207/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1197836823/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp212 rp213 h1 h2
  have hx6r : (177384187453484979/4600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (727353647624781003291/18841600000000000000) := imul_nn (177384187453484979/4600000000000000) (727353647624781003291/18841600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (113071/131072) (118609/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (905/1024) (2769/131072) (by norm_num) hx6
  have hc6r : (386094573/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6505595551/10000000000) := cos_encl2 _ (905/1024) (isub (386094573/625000000) (6505595551/10000000000) (imul_nn (3170423361/5000000000) (6342261997/10000000000) pt150.1 hd6.1 (by norm_num)) (imul_px (-81666777/5000000000) (81666777/5000000000) pt150.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (1519152973/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (983182597/1250000000) := sin_encl2 _ (905/1024) (iadd (1519152973/2000000000) (983182597/1250000000) (imul_nn (3864875091/5000000000) (7731475459/10000000000) pt150.2 hd6.1 (by norm_num)) (imul_px (-133985317/10000000000) (133985317/10000000000) pt150.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (386094573/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6505595551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (1519152973/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (983182597/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2015899809/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2245225567/10000000000) := imul_nn (2015899809/10000000000) (2245225567/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1239358017/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (271454527/1000000000) := imul_nn (1239358017/5000000000) (271454527/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (95260101/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4711235433/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-151189019/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-1038401011/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp214 rp215 h1 h2
  have hx7r : (192645104756383521/4600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (987412700458052331669/23552000000000000000) := imul_nn (192645104756383521/4600000000000000) (987412700458052331669/23552000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2191657/524288) (2215639/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (269/64) (11991/524288) (by norm_num) hx7
  have hc7r : (-20300141/40000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1168596199/2500000000) := cos_encl2 _ (269/64) (isub (-20300141/40000000) (-1168596199/2500000000) (imul_py (-4875347577/10000000000) (-4874072469/10000000000) pt153.1 hd7.1 (by norm_num)) (imul_nx (-199687673/10000000000) (199687673/10000000000) pt153.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-8842539953/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8617248101/10000000000) := sin_encl2 _ (269/64) (iadd (-8842539953/10000000000) (-8617248101/10000000000) (imul_py (-8731035793/10000000000) (-8728752261/10000000000) pt153.2 hd7.1 (by norm_num)) (imul_nx (-696901/62500000) (696901/62500000) pt153.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-20300141/40000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1168596199/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-8842539953/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-8617248101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-799157421/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1385281249/10000000000) := imul_px (-799157421/5000000000) (-1385281249/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-2784840331/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2553771829/10000000000) := imul_px (-2784840331/10000000000) (-2553771829/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1106044599/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (415744273/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-5808620711/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-4630573851/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp216 rp217 h1 h2
  have hx8r : (205864712626211199/4600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (4220682006538663525713/94208000000000000000) := imul_nn (205864712626211199/4600000000000000) (4220682006538663525713/94208000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (808343/1048576) (859753/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1629/2048) (25705/1048576) (by norm_num) hx8
  have hc8r : (6822747491/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7174987453/10000000000) := cos_encl2 _ (1629/2048) (isub (6822747491/10000000000) (7174987453/10000000000) (imul_nn (1749453957/2500000000) (1749979779/2500000000) pt156.1 hd8.1 (by norm_num)) (imul_px (-175068337/10000000000) (175068337/10000000000) pt156.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3483882237/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7313105117/10000000000) := sin_encl2 _ (1629/2048) (iadd (3483882237/5000000000) (7313105117/10000000000) (imul_nn (178484047/250000000) (7141507711/10000000000) pt156.2 hd8.1 (by norm_num)) (imul_px (-85798703/5000000000) (85798703/5000000000) pt156.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (6822747491/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (7174987453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3483882237/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7313105117/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (930031763/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (260928593/1250000000) := imul_nn (930031763/5000000000) (260928593/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (474899759/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2127611501/10000000000) := imul_nn (474899759/2500000000) (2127611501/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1018038181/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (338336433/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-156360867/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-50059247/200000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp218 rp219 h1 h2
  have hx9r : (54381308289048279/1150000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (4459748471888103601809/94208000000000000000) := imul_nn (54381308289048279/1150000000000000) (4459748471888103601809/94208000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (1733187/524288) (1760189/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (6823/2048) (13501/524288) (by norm_num) hx9
  have hc9r : (-9868756879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-610516219/625000000) := cos_encl2 _ (6823/2048) (isub (-9868756879/10000000000) (-610516219/625000000) (imul_py (-4910068087/5000000000) (-9816880209/10000000000) pt159.1 hd9.1 (by norm_num)) (imul_nx (-9724141/2000000000) (9724141/2000000000) pt159.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2140980487/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-65383823/400000000) := sin_encl2 _ (6823/2048) (iadd (-2140980487/10000000000) (-65383823/400000000) (imul_py (-1888101041/10000000000) (-1887475021/10000000000) pt159.2 hd9.1 (by norm_num)) (imul_nx (-126439723/5000000000) (126439723/5000000000) pt159.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-9868756879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-610516219/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2140980487/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-65383823/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-2677202157/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2416103/9765625) := imul_px (-2677202157/10000000000) (-2416103/9765625) hp9 hc9 (by norm_num)
  have hi9 : (-580806443/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-414007807/10000000000) := imul_px (-580806443/10000000000) (-414007807/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1394950567/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (183705841/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2244914059/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2916970157/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp220 rp221 h1 h2
  have hx10r : (22795592420631789/460000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (101600015486273751357/2048000000000000000) := imul_nn (22795592420631789/460000000000000) (101600015486273751357/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (5843819/1048576) (5900437/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (11469/2048) (28309/1048576) (by norm_num) hx10
  have hc10r : (1516608477/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7926681401/10000000000) := cos_encl2 _ (11469/2048) (isub (1516608477/2000000000) (7926681401/10000000000) (imul_nn (3876724283/5000000000) (387813761/500000000) pt162.1 hd10.1 (by norm_num)) (imul_nx (-170406181/10000000000) (170406181/10000000000) pt162.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1304261903/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6100208129/10000000000) := sin_encl2 _ (11469/2048) (iadd (-1304261903/2000000000) (-6100208129/10000000000) (imul_py (-6311908961/10000000000) (-6309608683/10000000000) pt162.2 hd10.1 (by norm_num)) (imul_px (-104700277/5000000000) (104700277/5000000000) pt162.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1516608477/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7926681401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1304261903/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-6100208129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (899110713/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2019954827/10000000000) := imul_nn (899110713/5000000000) (2019954827/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-415456039/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-289317253/2000000000) := imul_px (-415456039/2500000000) (-289317253/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (3193171993/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4959248283/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-3075826137/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2181778211/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp222 rp223 h1 h2
  have hx11r : (118695816003472983/2300000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (4867053595210847297097/94208000000000000000) := imul_nn (118695816003472983/2300000000000000) (4867053595210847297097/94208000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (175755/131072) (183157/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (701/512) (3701/131072) (by norm_num) hx11
  have hc11r : (862738473/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (71236241/312500000) := cos_encl2 _ (701/512) (isub (862738473/5000000000) (71236241/312500000) (imul_nn (20021191/100000000) (1001458779/5000000000) pt165.1 hd11.1 (by norm_num)) (imul_px (-138321077/5000000000) (138321077/5000000000) pt165.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4868451063/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1970783627/2000000000) := sin_encl2 _ (701/512) (iadd (4868451063/5000000000) (1970783627/2000000000) (imul_nn (4896728643/5000000000) (391894519/400000000) pt165.2 hd11.1 (by norm_num)) (imul_px (-1413879/250000000) (1413879/250000000) pt165.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (862738473/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (71236241/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4868451063/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1970783627/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (385512477/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (137234841/2500000000) := imul_nn (385512477/10000000000) (137234841/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (271931861/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2372915927/10000000000) := imul_nn (271931861/1250000000) (2372915927/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (357868447/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5508187647/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-1988098693/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-398128099/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp224 rp225 h1 h2
  have hx12r : (246005758328919237/4600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (5043662240302862111067/94208000000000000000) := imul_nn (246005758328919237/4600000000000000) (5043662240302862111067/94208000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3370149/1048576) (3431259/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3321/1024) (30555/1048576) (by norm_num) hx12
  have hc12r : (-9978007133/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982938069/2000000000) := cos_encl2 _ (3321/1024) (isub (-9978007133/10000000000) (-1982938069/2000000000) (imul_py (-4974230289/5000000000) (-99442369/100000000) pt168.1 hd12.1 (by norm_num)) (imul_nx (-5909311/2000000000) (5909311/2000000000) pt168.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-651930933/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-72364467/1000000000) := sin_encl2 _ (3321/1024) (iadd (-651930933/5000000000) (-72364467/1000000000) (imul_py (-7921629/78125000) (-126692253/1250000000) pt168.2 hd12.1 (by norm_num)) (imul_nx (-144946677/5000000000) (144946677/5000000000) pt168.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9978007133/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1982938069/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-651930933/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-72364467/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2281814233/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2097927849/10000000000) := imul_px (-2281814233/10000000000) (-2097927849/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-37271603/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-76560853/5000000000) := imul_px (-37271603/1250000000) (-76560853/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (1296870237/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1705129899/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-427437021/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-2143762201/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp226 rp227 h1 h2
  have hx13r : (253929986388599301/4600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (520612644487928595717/9420800000000000000) := imul_nn (253929986388599301/4600000000000000) (520612644487928595717/9420800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5176487/1048576) (5239641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2543/512) (31577/1048576) (by norm_num) hx13
  have hc13r : (2224134161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808172793/10000000000) := cos_encl2 _ (2543/512) (isub (2224134161/10000000000) (2808172793/10000000000) (imul_nn (503116579/2000000000) (2516724059/10000000000) pt171.1 hd13.1 (by norm_num)) (imul_nx (-145724367/5000000000) (145724367/5000000000) pt171.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4876956943/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1199743423/1250000000) := sin_encl2 _ (2543/512) (iadd (-4876956943/5000000000) (-1199743423/1250000000) (imul_py (-483906241/500000000) (-193474729/200000000) pt171.2 hd13.1 (by norm_num)) (imul_px (-37894533/5000000000) (37894533/5000000000) pt171.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (2224134161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (2808172793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4876956943/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1199743423/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (223828839/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (153094749/2500000000) := imul_nn (223828839/5000000000) (153094749/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1063519311/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-965902803/5000000000) := imul_px (-1063519311/5000000000) (-965902803/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (348905583/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (2011319397/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-100022013/156250000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-4075567807/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp228 rp229 h1 h2
  have hx14r : (3265833445397721/57500000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (669568100501395802661/11776000000000000000) := imul_nn (3265833445397721/57500000000000) (669568100501395802661/11776000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (260497/1048576) (325231/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (143/512) (32367/1048576) (by norm_num) hx14
  have hc14r : (4761410009/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9697590819/10000000000) := cos_encl2 _ (143/512) (isub (4761410009/5000000000) (9697590819/10000000000) (imul_nn (1200989463/1250000000) (9612495133/10000000000) pt174.1 hd14.1 (by norm_num)) (imul_px (-42547843/5000000000) (42547843/5000000000) pt174.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (2458770603/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (3053512813/10000000000) := sin_encl2 _ (143/512) (iadd (2458770603/10000000000) (3053512813/10000000000) (imul_nn (2755485033/10000000000) (2756798383/10000000000) pt174.2 hd14.1 (by norm_num)) (imul_px (-29671443/1000000000) (29671443/1000000000) pt174.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4761410009/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (9697590819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (2458770603/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (3053512813/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (365986601/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1011860373/5000000000) := imul_nn (365986601/2000000000) (1011860373/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (94496913/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (637215711/10000000000) := imul_nn (94496913/2000000000) (637215711/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (89361523/250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (302317977/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-5928924267/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-107448503/312500000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp230 rp231 h1 h2
  have hx15r : (268096969909025829/4600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (21471019320831215421/368000000000000000) := imul_nn (268096969909025829/4600000000000000) (21471019320831215421/368000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (1816963/1048576) (1883773/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (1807/1024) (33405/1048576) (by norm_num) hx15
  have hc15r : (-559752639/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-20160217/125000000) := cos_encl2 _ (1807/1024) (isub (-559752639/2500000000) (-20160217/125000000) (imul_py (-385280547/2000000000) (-1925425181/10000000000) pt177.1 hd15.1 (by norm_num)) (imul_px (-312607821/10000000000) (312607821/10000000000) pt177.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1218293081/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (4937032407/5000000000) := sin_encl2 _ (1807/1024) (iadd (1218293081/1250000000) (4937032407/5000000000) (imul_nn (1961543001/2000000000) (9812694457/10000000000) pt177.2 hd15.1 (by norm_num)) (imul_nx (-61370357/10000000000) (61370357/10000000000) pt177.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-559752639/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-20160217/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1218293081/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (4937032407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-224244757/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-296843687/10000000000) := imul_px (-224244757/5000000000) (-296843687/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (896921423/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (30903819/156250000) := imul_nn (896921423/5000000000) (30903819/156250000) hp15 hs15 (by norm_num)
  have hS15 : (1562985703/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (5749515853/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-4135081421/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-9128173/62500000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-145983801/625000000) (-1172239277/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-89090664559/10000000000) (-15716332643/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (-672734271/1000000000) (-890531061/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (-19630749617/2000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (-9264389967/2500000000) := iadd (-19630749617/2000000000) (-9264389967/2500000000) (iadd (-731411243/80000000) (-32604904563/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (67276341129/10000000000) (123873785323/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (27384519/500000000) (419969207/2500000000) hM hI15 (by norm_num)
  have f3 := icmul (2690764269/1000000000) (92711457/31250000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (35928798061/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (96418452253/10000000000) := isub (35928798061/10000000000) (96418452253/10000000000) (isub (65596464301/10000000000) (123326094943/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (55658191/5000000000) (91099433/5000000000) hM hr15 (by norm_num)
  have u2 := imul_nn (9651654443/2500000000) (42612818341/10000000000) hT hi15 (by norm_num)
  have hY := iadd (19358967077/5000000000) (42795017207/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-9662742951/10000000000) (-3194296197/5000000000) hT hr15 (by norm_num)
  have v2 := imul_py (-401749647/5000000000) (-672691067/10000000000) hM hi15 (by norm_num)
  have hYI := isub (-2247512971/2500000000) (-55850931/100000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-4644444257327/10000000000) (-1158519778621/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (40353260869/10000000000) (53862702743/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (137559713019/10000000000) (208298454777/10000000000) hw hr15 (by norm_num)
  have g2 := imul_nn (226210651/312500000) (5326602293/5000000000) hwi hi15 (by norm_num)
  have hZ := iadd (144798453851/10000000000) (218951659363/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1207842869/5000000000) (-1197861073/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-459299406989/5000000000) (-831280966731/10000000000) hw hi15 (by norm_num)
  have hZI := isub (828865280993/10000000000) (183480190581/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-23749364167/2000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (-55200128837/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (43326151727/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (26502537539/2500000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (55200128837/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_neg (d := (55200128837/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (43326151727/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (19/32) (5/8) (2029719/94208) (1680297/8388608) (55200128837/10000000000) (43326151727/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (2029719/94208) ≤ t) (h4 : t ≤ (1015959/47104)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2029719/94208) ≤ t ∧ t ≤ (1015959/47104) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp204 rp205 h1 h2
  have hx2r : (703447001088530668533/47104000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (352104558207702174903/23552000000000000000) := imul_nn (703447001088530668533/47104000000000000000) (352104558207702174903/23552000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 2 (620561/262144) (624879/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (4865/2048) (2159/262144) (by norm_num) hx2
  have hc2r : (-7263273441/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3574412069/5000000000) := cos_encl2 _ (4865/2048) (isub (-7263273441/10000000000) (-3574412069/5000000000) (imul_py (-720617099/1000000000) (-7205926589/10000000000) pt189.1 hd2.1 (by norm_num)) (imul_px (-57102451/10000000000) (57102451/10000000000) pt189.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (859218479/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6992682039/10000000000) := sin_encl2 _ (4865/2048) (iadd (859218479/1250000000) (6992682039/10000000000) (imul_nn (3466548681/5000000000) (6933332509/10000000000) pt189.2 hd2.1 (by norm_num)) (imul_nx (-5934953/1000000000) (5934953/1000000000) pt189.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7263273441/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3574412069/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (859218479/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6992682039/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-96255581/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4635437821/10000000000) := imul_px (-96255581/200000000) (-4635437821/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4457072947/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4524883/9765625) := imul_nn (4457072947/10000000000) (4524883/9765625) hp2 hs2 (by norm_num)
  have hS2 : (103744419/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5364562179/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4457072947/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4524883/9765625) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp206 rp207 h1 h2
  have hx3r : (1114937117970627931491/47104000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1116145042183867555041/47104000000000000000) := imul_nn (1114937117970627931491/47104000000000000000) (1116145042183867555041/47104000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 3 (5054275/1048576) (5081277/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4949/1024) (13501/1048576) (by norm_num) hx3
  have hc3r : (1075345843/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1331085741/10000000000) := cos_encl2 _ (4949/1024) (isub (1075345843/10000000000) (1331085741/10000000000) (imul_nn (601582961/5000000000) (601632831/5000000000) pt190.1 hd3.1 (by norm_num)) (imul_nx (-127820079/10000000000) (127820079/10000000000) pt190.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (-9942836357/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4955514023/5000000000) := sin_encl2 _ (4949/1024) (iadd (-9942836357/10000000000) (-4955514023/5000000000) (imul_py (-9927343641/10000000000) (-4963260381/5000000000) pt190.2 hd3.1 (by norm_num)) (imul_px (-3873179/2500000000) (3873179/2500000000) pt190.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1075345843/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1331085741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (-9942836357/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4955514023/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (270593417/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (86661347/1250000000) := imul_nn (270593417/5000000000) (86661347/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (-517868723/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4987900343/10000000000) := imul_px (-517868723/1000000000) (-4987900343/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (716050973/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1211570591/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-721614283/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-354420151/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp208 rp209 h1 h2
  have hx4r : (1406894002178005156401/47104000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (70420911641495326401/2355200000000000000) := imul_nn (1406894002178005156401/47104000000000000000) (70420911641495326401/2355200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 4 (4965091/1048576) (4999453/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9731/2048) (17181/1048576) (by norm_num) hx4
  have hc4r : (4537621/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (277192453/5000000000) := cos_encl2 _ (9731/2048) (isub (4537621/200000000) (277192453/5000000000) (imul_nn (390606757/10000000000) (390659199/10000000000) pt191.1 hd4.1 (by norm_num)) (imul_nx (-163725707/10000000000) (163725707/10000000000) pt191.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4999383669/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9984624043/10000000000) := sin_encl2 _ (9731/2048) (iadd (-4999383669/5000000000) (-9984624043/10000000000) (imul_py (-2498091589/2500000000) (-399641001/400000000) pt191.2 hd4.1 (by norm_num)) (imul_px (-3200491/5000000000) (3200491/5000000000) pt191.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4537621/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (277192453/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4999383669/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9984624043/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (47695849/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (243410007/10000000000) := imul_nn (47695849/5000000000) (243410007/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2195045349/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-262375991/625000000) := imul_px (-2195045349/5000000000) (-262375991/625000000) hp4 hs4 (by norm_num)
  have hS4 : (2911899741/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3150631481/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-5111704981/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-4552436007/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp210 rp211 h1 h2
  have hx5r : (3266706710185935290073/94208000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (163512293207954000541/4710400000000000000) := imul_nn (3266706710185935290073/94208000000000000000) (163512293207954000541/4710400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 5 (3417857/1048576) (3457279/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3357/1024) (19711/1048576) (by norm_num) hx5
  have hc5r : (-9932295153/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4939650531/5000000000) := cos_encl2 _ (3357/1024) (isub (-9932295153/10000000000) (-4939650531/5000000000) (imul_py (-619167079/625000000) (-9904922951/10000000000) pt192.1 hd5.1 (by norm_num)) (imul_nx (-25621889/10000000000) (25621889/10000000000) pt192.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-154924489/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294138817/2500000000) := sin_encl2 _ (3357/1024) (iadd (-154924489/1000000000) (-294138817/2500000000) (imul_py (-1363020489/10000000000) (-1362779669/10000000000) pt192.2 hd5.1 (by norm_num)) (imul_nx (-186224401/10000000000) (186224401/10000000000) pt192.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9932295153/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4939650531/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-154924489/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-294138817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3819762231/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-361301533/1000000000) := imul_px (-3819762231/10000000000) (-361301533/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-4766469/80000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-53785589/1250000000) := imul_px (-4766469/80000000) (-53785589/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (2004037251/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (168015477/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-2853756803/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-4982720719/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp212 rp213 h1 h2
  have hx6r : (3636768238120202808999/94208000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (364070831719673946651/9420800000000000000) := imul_nn (3636768238120202808999/94208000000000000000) (364070831719673946651/9420800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 6 (948189/1048576) (992291/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1895/2048) (22051/1048576) (by norm_num) hx6
  have hc6r : (1169338579/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3091994381/5000000000) := cos_encl2 _ (1895/2048) (isub (1169338579/2000000000) (3091994381/5000000000) (imul_nn (60146757/100000000) (6016005957/10000000000) pt193.1 hd6.1 (by norm_num)) (imul_px (-33596561/2000000000) (33596561/2000000000) pt193.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (31438763/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2028620977/2500000000) := sin_encl2 _ (1895/2048) (iadd (31438763/40000000) (2028620977/2500000000) (imul_nn (7986204181/10000000000) (7987970477/10000000000) pt193.2 hd6.1 (by norm_num)) (imul_px (-126513431/10000000000) (126513431/10000000000) pt193.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1169338579/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3091994381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (31438763/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2028620977/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1907943661/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2134231919/10000000000) := imul_nn (1907943661/10000000000) (2134231919/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (20037833/78125000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1400244343/5000000000) := imul_nn (20037833/78125000) (1400244343/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (244498807/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4822479551/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1571335491/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-2182232033/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp214 rp215 h1 h2
  have hx7r : (3949650801828505089501/94208000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (494241232281247989909/11776000000000000000) := imul_nn (3949650801828505089501/94208000000000000000) (494241232281247989909/11776000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 6 (2215471/524288) (2239441/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (8701/2048) (11985/524288) (by norm_num) hx7
  have hc7r : (-4678421459/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1067092547/2500000000) := cos_encl2 _ (8701/2048) (isub (-4678421459/10000000000) (-1067092547/2500000000) (imul_py (-894796061/2000000000) (-2236405671/5000000000) pt194.1 hd7.1 (by norm_num)) (imul_nx (-102220577/5000000000) (102220577/5000000000) pt194.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-452281139/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1104842437/1250000000) := sin_encl2 _ (8701/2048) (iadd (-452281139/500000000) (-1104842437/1250000000) (imul_py (-4471674749/5000000000) (-4470506389/5000000000) pt194.2 hd7.1 (by norm_num)) (imul_nx (-51136641/5000000000) (51136641/5000000000) pt194.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4678421459/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1067092547/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-452281139/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1104842437/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-368351651/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1264956447/10000000000) := imul_px (-368351651/2500000000) (-1264956447/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1424399283/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-2619412099/10000000000) := imul_px (-1424399283/5000000000) (-2619412099/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (609643577/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (111172597/312500000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-1497867387/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (-1200411033/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp216 rp217 h1 h2
  have hx8r : (4220682006534957258819/94208000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2112627349244409722193/47104000000000000000) := imul_nn (4220682006534957258819/94208000000000000000) (2112627349244409722193/47104000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 7 (859239/1048576) (910233/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (27/32) (25497/1048576) (by norm_num) hx8
  have hc8r : (6463018791/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6828330809/10000000000) := cos_encl2 _ (27/32) (isub (6463018791/10000000000) (6828330809/10000000000) (imul_nn (1661173081/2500000000) (1661664319/2500000000) pt195.1 hd8.1 (by norm_num)) (imul_px (-181673533/10000000000) (181673533/10000000000) pt195.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (7307580851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (954128457/1250000000) := sin_encl2 _ (27/32) (iadd (7307580851/10000000000) (954128457/1250000000) (imul_nn (7469199867/10000000000) (2918519/3906250) pt195.2 hd8.1 (by norm_num)) (imul_px (-20202377/1250000000) (20202377/1250000000) pt195.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (6463018791/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (6828330809/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (7307580851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (954128457/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (1761991857/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (99328773/500000000) := imul_nn (1761991857/10000000000) (99328773/500000000) hp8 hc8 (by norm_num)
  have hi8 : (1992242073/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (444137399/2000000000) := imul_nn (1992242073/10000000000) (444137399/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (840113233/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1386024641/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-159969099/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (-2580957137/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp218 rp219 h1 h2
  have hx9r : (1114937117971098826299/23552000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2232290084366833954449/47104000000000000000) := imul_nn (1114937117971098826299/23552000000000000000) (2232290084366833954449/47104000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 7 (3520153/1048576) (3574119/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (433/128) (26983/1048576) (by norm_num) hx9
  have hc9r : (-488597289/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-602861561/625000000) := cos_encl2 _ (433/128) (isub (-488597289/500000000) (-602861561/625000000) (imul_py (-2427618229/2500000000) (-121340723/125000000) pt196.1 hd9.1 (by norm_num)) (imul_nx (-1921027/312500000) (1921027/312500000) pt196.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-659688217/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-53455071/250000000) := sin_encl2 _ (433/128) (iadd (-659688217/2500000000) (-53455071/250000000) (imul_py (-95554933/400000000) (-2388082383/10000000000) pt196.2 hd9.1 (by norm_num)) (imul_nx (-249879543/10000000000) (249879543/10000000000) pt196.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-488597289/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-602861561/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-659688217/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-53455071/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-530187837/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-610767329/2500000000) := imul_px (-530187837/2000000000) (-610767329/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-715842427/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-541560667/10000000000) := imul_px (-715842427/10000000000) (-541560667/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (77481349/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (24226791/78125000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2357534951/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-780629451/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp220 rp221 h1 h2
  have hx10r : (467360071236488223609/9420800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (50855044532479222077/1024000000000000000) := imul_nn (467360071236488223609/9420800000000000000) (50855044532479222077/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 7 (2950051/524288) (2978397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (11579/2048) (14173/524288) (by norm_num) hx10
  have hc10r : (61889573/78125000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8243072029/10000000000) := cos_encl2 _ (11579/2048) (isub (61889573/78125000) (8243072029/10000000000) (imul_nn (8080991799/10000000000) (4041972787/5000000000) pt197.1 hd10.1 (by norm_num)) (imul_nx (-31825291/2000000000) (31825291/2000000000) pt197.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1220988443/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5665727181/10000000000) := sin_encl2 _ (11579/2048) (iadd (-1220988443/2000000000) (-5665727181/10000000000) (imul_py (-5886410109/10000000000) (-5884259287/10000000000) pt197.2 hd10.1 (by norm_num)) (imul_px (-109266053/5000000000) (109266053/5000000000) pt197.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (61889573/78125000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8243072029/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1220988443/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-5665727181/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (939284477/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (420116119/2000000000) := imul_nn (939284477/5000000000) (420116119/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1555721351/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-134355467/1000000000) := imul_px (-1555721351/10000000000) (-134355467/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (1714097967/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5201609843/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (-6270791253/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (-2233036237/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp222 rp223 h1 h2
  have hx11r : (2433526797603567470523/47104000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2436163283457866438217/47104000000000000000) := imul_nn (2433526797603567470523/47104000000000000000) (2436163283457866438217/47104000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 8 (732555/524288) (761973/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (2919/2048) (14709/524288) (by norm_num) hx11
  have hc11r : (292936733/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (345498441/2000000000) := cos_encl2 _ (2919/2048) (isub (292936733/2500000000) (345498441/2000000000) (imul_nn (289866853/2000000000) (181238109/1250000000) pt198.1 hd11.1 (by norm_num)) (imul_px (-277587333/10000000000) (277587333/10000000000) pt198.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (615609953/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (198700157/200000000) := sin_encl2 _ (2919/2048) (iadd (615609953/625000000) (198700157/200000000) (imul_nn (9890436607/10000000000) (9894330491/10000000000) pt198.2 hd11.1 (by norm_num)) (imul_px (-40677359/10000000000) (40677359/10000000000) pt198.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (292936733/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (345498441/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (615609953/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (198700157/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (261796057/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (415996329/10000000000) := imul_nn (261796057/10000000000) (415996329/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1100334923/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2392443091/10000000000) := imul_nn (1100334923/5000000000) (2392443091/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3689991991/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1404401543/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-4070121407/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (-2073629383/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp224 rp225 h1 h2
  have hx12r : (5043662240299147725297/94208000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2524563275012873943387/47104000000000000000) := imul_nn (5043662240299147725297/94208000000000000000) (2524563275012873943387/47104000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 8 (3430969/1048576) (3492295/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6761/2048) (30663/1048576) (by norm_num) hx12
  have hc12r : (-9919282479/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9822070511/10000000000) := cos_encl2 _ (6761/2048) (isub (-9919282479/10000000000) (-9822070511/10000000000) (imul_py (-1234098389/1250000000) (-4934282939/5000000000) pt199.1 hd12.1 (by norm_num)) (imul_nx (-46495367/10000000000) (46495367/10000000000) pt199.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1878697163/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1300607079/10000000000) := sin_encl2 _ (6761/2048) (iadd (-1878697163/10000000000) (-1300607079/10000000000) (imul_py (-49687251/312500000) (-158931221/1000000000) pt199.2 hd12.1 (by norm_num)) (imul_nx (-288705131/10000000000) (288705131/10000000000) pt199.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9919282479/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9822070511/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1878697163/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1300607079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2268384823/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-519582421/2500000000) := imul_px (-2268384823/10000000000) (-519582421/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-42962867/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-275205751/10000000000) := imul_px (-42962867/1000000000) (-275205751/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (5553153/39062500) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (442409561/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-4499750077/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (-1174417567/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp226 rp227 h1 h2
  have hx13r : (5206126444875569541681/94208000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (260588338425817292037/4710400000000000000) := imul_nn (5206126444875569541681/94208000000000000000) (260588338425817292037/4710400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 8 (5238993/1048576) (5302063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (5147/1024) (31535/1048576) (by norm_num) hx13
  have hc13r : (350126569/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (3374486623/10000000000) := cos_encl2 _ (5147/1024) (isub (350126569/1250000000) (3374486623/10000000000) (imul_nn (192940703/625000000) (3088447927/10000000000) pt200.1 hd13.1 (by norm_num)) (imul_nx (-35754837/1250000000) (35754837/1250000000) pt200.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9604006861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9413940973/10000000000) := sin_encl2 _ (5147/1024) (iadd (-9604006861/10000000000) (-9413940973/10000000000) (imul_py (-2377781127/2500000000) (-4753411663/5000000000) pt200.2 hd13.1 (by norm_num)) (imul_px (-92882353/10000000000) (92882353/10000000000) pt200.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (350126569/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (3374486623/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9604006861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9413940973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (563767599/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (147175041/2000000000) := imul_nn (563767599/10000000000) (147175041/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2094348357/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1894770123/10000000000) := imul_px (-2094348357/10000000000) (-1894770123/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (1985374767/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (4275151693/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-3297049217/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (-4243605257/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp228 rp229 h1 h2
  have hx14r : (66956810050093099701/1177600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (335146755692437021221/5888000000000000000) := imul_nn (66956810050093099701/1177600000000000000) (335146755692437021221/5888000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 9 (325049/1048576) (389703/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (349/1024) (32327/1048576) (by norm_num) hx14
  have hc14r : (931727837/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9527858403/10000000000) := cos_encl2 _ (349/1024) (isub (931727837/1000000000) (9527858403/10000000000) (imul_nn (376813157/400000000) (1178100981/1250000000) pt201.1 hd14.1 (by norm_num)) (imul_px (-20610111/2000000000) (20610111/2000000000) pt201.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (1525226693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (227072799/625000000) := sin_encl2 _ (349/1024) (iadd (1525226693/5000000000) (227072799/625000000) (imul_nn (3341014837/10000000000) (3342603333/10000000000) pt201.2 hd14.1 (by norm_num)) (imul_px (-290561451/10000000000) (290561451/10000000000) pt201.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (931727837/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (9527858403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (1525226693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (227072799/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (5595111/31250000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (248537563/1250000000) := imul_nn (5595111/31250000) (248537563/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (586184063/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (94772391/1250000000) := imul_nn (586184063/10000000000) (94772391/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (3775810287/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (6263452197/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-6007914371/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-3485426129/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp230 rp231 h1 h2
  have hx15r : (5496580946129070672849/94208000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (10747140524462923581/184000000000000000) := imul_nn (5496580946129070672849/94208000000000000000) (10747140524462923581/184000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 9 (1883753/1048576) (1950103/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (117/64) (33175/1048576) (by norm_num) hx15
  have hc15r : (-2850944993/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (-559435791/2500000000) := cos_encl2 _ (117/64) (isub (-2850944993/10000000000) (-559435791/2500000000) (imul_py (-2544980943/10000000000) (-1271853607/5000000000) pt202.1 hd15.1 (by norm_num)) (imul_px (-6119281/200000000) (6119281/200000000) pt202.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (9360717/9765625) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((9:ℕ):ℝ) * (2 * Real.pi)) ≤ (9751251233/10000000000) := sin_encl2 _ (117/64) (iadd (9360717/9765625) (9751251233/10000000000) (imul_nn (4832946343/5000000000) (1934146551/2000000000) pt202.2 hd15.1 (by norm_num)) (imul_nx (-40259239/5000000000) (40259239/5000000000) pt202.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (-2850944993/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-559435791/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (9360717/9765625) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (9751251233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (-35691517/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-102965771/2500000000) := imul_px (-35691517/625000000) (-102965771/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (441053943/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (976621997/5000000000) := imul_nn (441053943/2500000000) (976621997/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (640949203/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (5851589113/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-4243698599/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-306436427/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-1188604039/5000000000) (-240355951/2000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-91529886739/10000000000) (-16505494177/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (-107074551/125000000) (-308897313/500000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (-102473058897/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (-40390714369/10000000000) := iadd (-102473058897/10000000000) (-40390714369/10000000000) (iadd (-93907094817/10000000000) (-34212768109/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17261628197/2500000000) (63104774793/5000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (5745683/100000000) (431000639/2500000000) hM hI15 (by norm_num)
  have f3 := icmul (1323161829/500000000) (2929865991/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (19011925161/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (49585872353/5000000000) := isub (19011925161/5000000000) (49585872353/5000000000) (isub (8415313779/1250000000) (62817490643/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (9653041/625000000) (231994861/10000000000) hM hr15 (by norm_num)
  have u2 := imul_nn (950254297/250000000) (4212839281/1000000000) hT hi15 (by norm_num)
  have hY := iadd (4770577567/1250000000) (42360387671/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1539619477/1250000000) (-1774724709/2000000000) hT hr15 (by norm_num)
  have v2 := imul_py (-793505373/10000000000) (-330790457/5000000000) hM hi15 (by norm_num)
  have hYI := isub (-5827687451/5000000000) (-2020029543/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1163626949279/2500000000) (-2322065878663/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (40397027057/10000000000) (2696052883/500000000) hT h2s (by norm_num)
  have g1 := imul_nx (191274642807/10000000000) (66450577667/2500000000) hw hr15 (by norm_num)
  have g2 := imul_nn (7126907227/10000000000) (10532098203/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (99200775017/5000000000) (276334408871/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1539619477/5000000000) (-831902207/5000000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-36365557599/400000000) (-102415631169/1250000000) hw hi15 (by norm_num)
  have hZI := isub (408122905199/5000000000) (907475135561/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-1225510219/100000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (-14484458369/2500000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (23299304177/5000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (6877560043/625000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (14484458369/2500000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_neg (d := (14484458369/2500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (23299304177/5000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (19/32) (5/8) (1015959/47104) (1680297/8388608) (14484458369/2500000000) (23299304177/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

end RB2_H2_c1
end EM

#print axioms EM.RB2_H2_c1.tile0
#print axioms EM.RB2_H2_c1.tile1
#print axioms EM.RB2_H2_c1.tile2
#print axioms EM.RB2_H2_c1.tile3
#print axioms EM.RB2_H2_c1.tile4
#print axioms EM.RB2_H2_c1.tile5
#print axioms EM.RB2_H2_c1.tile6
#print axioms EM.RB2_H2_c1.tile7
